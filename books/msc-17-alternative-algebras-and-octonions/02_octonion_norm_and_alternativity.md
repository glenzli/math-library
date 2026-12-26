# 第二章　八元数的乘法范数与交替性

第一章的共轭给每个非零八元数写出一个左右都乘成单位的元素。要用它求解乘法方程，还要知道固定一个非零因子时，另一个因子能否从积中唯一恢复。结合代数可以移动括号来消去因子，在这里则要先从两个四元数坐标算出平方范数。展开两个槽时都会出现交叉项，它们的抵消取决于四元数实部的循环性。经过这一步，才可以进一步查清哪些括号能换位。

## 2.1 两个交叉项为什么相消

沿用[第一章](01_associators_and_cayley_dickson_doubling.md)的实代数与倍增公式。略记 $N_{\mathbb H}$ 为 $N_H$、$N_{\mathbb O}$ 为 $N$，并写 $\operatorname{Re}q=(q+\bar q)/2$ 为四元数的实部，视为实标量。四元数结合，且
$$
(uv)\overline{uv}=u(v\bar v)\bar u=N_H(u)N_H(v)1.
$$
由此 $N_H$ 可乘。又因复矩阵模型中 $\operatorname{Re}q$ 是迹的一半，得 $\operatorname{Re}(uv)=\operatorname{Re}(vu)$。于是结合乘积的实部在循环移动因子时不变。对 $p,q\in\mathbb H$，展开 $(p\pm q)(\bar p\pm\bar q)$，得到
$$
N_H(p\pm q)=N_H(p)+N_H(q)\pm2\operatorname{Re}(p\bar q).
$$

**定理 2.1（八元数的平方范数可乘）。** 对任意 $x,y\in\mathbb O$，$N(xy)=N(x)N(y)$，其中 $N((a,b))=N_H(a)+N_H(b)$。因而通常的欧氏范数 $\|x\|=\sqrt{N(x)}$ 也可乘。

**证明。** 写 $x=(a,b)$、$y=(c,d)$。两个槽的平方范数是 $N_H(ac-\bar d b)$ 和 $N_H(da+b\bar c)$。按上述加减公式展开，第一槽的交叉项为 $-2\operatorname{Re}(ac\bar b d)$，因为 $\overline{\bar d b}=\bar b d$。第二槽的交叉项为 $2\operatorname{Re}(dac\bar b)$，因为 $\overline{b\bar c}=c\bar b$。这两项由四元数实部的循环性相消。余下四项相加是
$$
N_H(a)N_H(c)+N_H(d)N_H(b)+N_H(d)N_H(a)+N_H(b)N_H(c)
=(N_H(a)+N_H(b))(N_H(c)+N_H(d)).
$$
这里用到的结合性都发生在四元数坐标内部。平方范数非负，取非负平方根便给出 $\|xy\|=\|x\|\|y\|$。

称一个有限维实代数为除代数，如果对每个非零 $x$，左、右乘映射 $L_x(y)=xy$、$R_x(y)=yx$ 都是可逆线性映射，也就是固定任一非零因子时乘法方程都有唯一解。对非零八元数 $x$，由定理 2.1，$xy=0$ 蕴含 $N(y)=0$，即 $y=0$。右乘同理，有限维保证单射就是满射。因此 $\mathbb O$ 是带可乘范数的除代数。其非零元素还有两侧逆元 $\bar x/N(x)$，因为第一章已证明 $x\bar x=\bar x x=N(x)1$。

## 2.2 从共轭恢复重复因子的结合律

将 $x^2$ 写成 $t_D(x)x-N(x)1$ 后，左交替律所需的 $L_x^2=L_{x^2}$ 可化为另一个算子等式。由于 $\bar x=t_D(x)1-x$，只要知道 $L_x L_{\bar x}=N(x)I$，就可以展开 $L_{\bar x}$ 并将 $L_x^2$ 解出来。

**定理 2.2（八元数满足交替律）。** 对每个 $x\in\mathbb O$，
$$
L_xL_{\bar x}=L_{\bar x}L_x=N(x)I ,
$$
其中 $I$ 为 $\mathbb O$ 上的恒等线性映射。左右交替律在 $\mathbb O$ 上都成立。

**证明。** 令 $x=(a,b)$、$y=(c,d)$，于是
$$
\bar x y=(\bar a c+\bar d b,\;d\bar a-b\bar c).
$$
用同一公式左乘 $x$。第一槽等于
$$
\begin{aligned}
a(\bar a c+\bar d b)-\overline{d\bar a-b\bar c}\,b
 &=N_H(a)c+a\bar d b-(a\bar d-c\bar b)b\\
 &=(N_H(a)+N_H(b))c .
\end{aligned}
$$
第二槽等于
$$
\begin{aligned}
(d\bar a-b\bar c)a+b\overline{\bar a c+\bar d b}
 &=dN_H(a)-b\bar c a+b(\bar c a+\bar b d)\\
 &=(N_H(a)+N_H(b))d .
\end{aligned}
$$
所以 $x(\bar x y)=N(x)y$。用 $\bar x$ 代替 $x$，由 $N(\bar x)=N(x)$ 得 $\bar x(x y)=N(x)y$。另一方面，
$$
L_x^2=t_D(x)L_x-L_x L_{\bar x}
=t_D(x)L_x-N(x)I=L_{x^2}.
$$
这就是左交替律。共轭把 $(yx)x$ 变成 $\bar x(\bar x\bar y)$，把 $y(x^2)$ 变成 $(\bar x)^2\bar y$，所以左交替律也给出右交替律。

对 $x\ne0$，上式给出 $L_x^{-1}=N(x)^{-1}L_{\bar x}$。对 $x(\bar x y)=N(x)y$ 和 $\bar x(xy)=N(x)y$ 取共轭，可同样得到 $R_x^{-1}=N(x)^{-1}R_{\bar x}$。因此 $xz=y$ 的唯一解为 $z=(\bar x y)/N(x)$，而 $zx=y$ 的唯一解为 $z=(y\bar x)/N(x)$。

**例题 2.3（乘积只剩一个槽）。** 取 $x=(i,1)$、$y=(j,k)$。第一槽为 $ij-\bar k=k+k=2k$，第二槽为 $ki+\bar j=j-j=0$。故 $xy=(2k,0)$，且两个输入的平方范数都为 $2$，积的平方范数为 $4$。若只给定 $x$ 与积，再求右边的因子，计算
$$
\bar x(2k,0)=(-i,-1)(2k,0)=(2j,2k).
$$
除以 $N(x)=2$，恰得原来的 $y$。这里用的是已验证的左乘逆算子，因此恢复时没有把三个不同因子任意改括号。

## 习题

[查看本章题解](SOLUTIONS.md#第二章)

<div data-mb-exercise="ch02-ex01">

**练习 2.1（两项抵消仍可各自非零）。** 取 $x=(1+i,1)$、$y=(1,i)$。计算 $xy$ 的两个槽、证明定理 2.1 时出现的两个交叉项，以及 $N(x)$、$N(y)$、$N(xy)$。

</div>

<div data-mb-exercise="ch02-ex02">

**练习 2.2（左除与右除）。** 令 $x=1+\ell$。分别求八元数方程 $xu=i$ 与 $vx=i$ 的解，用原乘法逐项核对，并判断两个解是否相同。

</div>

<div data-mb-exercise="ch02-ex03">

**练习 2.3（共轭如何交换左右乘）。** 令 $C(y)=\bar y$。证明 $CL_xC=R_{\bar x}$，再用定理 2.2 给出 $R_x R_{\bar x}$ 与 $R_{\bar x}R_x$。若 $x=(i,j)$，进一步求 $L_x^2$ 与 $R_x^2$。

</div>

<div data-mb-exercise="ch02-ex04">

**练习 2.4（单位虚方向的左乘）。** 用 $N$ 的极化定义八元数的欧氏内积。若 $u$ 满足 $\bar u=-u$ 且 $N(u)=1$，证明 $L_u$ 是等距线性映射，且对欧氏内积是斜自伴的。写出 $u=\ell$ 时对一般 $(a,b)$ 的作用。

</div>

<div data-mb-exercise="ch02-ex05">

**练习 2.5（两个左乘算子如何相加）。** 从左交替律证明 $L_x L_y+L_y L_x=L_{xy+yx}$。取 $x=i,y=\ell$，分别算它们的两种算子复合在 $j$ 上的值，并与 $L_{i\ell}j$ 比较。

</div>
