"""Physical depth-21 bond at the two historical full-parity regression widths."""


def depth_21(width):
    age = 19 + width
    origin = age + 2
    row = 1 << origin
    for _ in range(age):
        row = (row << 1) ^ (row | (row >> 1))
    west = origin + age - 21
    pair = (row >> west) & 3
    assert pair == 3
    print(f"d={width} age={age} depth=21 site={age - 21} adjacent=(1,1) emission=1")


if __name__ == "__main__":
    for width in (512, 1280):
        depth_21(width)
