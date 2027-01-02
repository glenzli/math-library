# 第七十八章　Cauchy 积分的边界值与 Sokhotski–Plemelj 跳跃公式

实轴上的可积密度通过 Cauchy 核积分可在上下半平面分别定义全纯函数。本章在密度满足局部 Hölder 条件时建立 Sokhotski–Plemelj 非切向边界值公式：两个边界值的平均由对称主值给出，而两者之差等于原密度的相应点值。证明将密度分解为局部常数项与可积余项，并分别计算二者的极限，由此确定跳跃公式中的符号和系数。

## 78.1 变换与对称主值

设 $g\in L^1(\mathbb R)$，允许复值。对 $z\notin\mathbb R$ 定义
$$
           C_g(z)=\frac{1}{2\pi i}\int_{\mathbb R}\frac{g(t)}{t-z}\,dt.
 \tag{78.1}
$$
在上半平面或下半平面的任意紧子集上，核的分母绝对值具有统一正下界，故可在积分号内求复导数。因此 $C_g$ 在两个半平面内分别全纯。于 $x$ 处定义 Cauchy 主值为
$$
 \operatorname{pv}\int_{\mathbb R}\frac{g(t)}{t-x}\,dt
 =\lim_{\varepsilon\downarrow0}
           \int_{|t-x|>\varepsilon}\frac{g(t)}{t-x}\,dt,
 \tag{78.2}
$$
前提是上述极限存在。积分时删去以 $x$ 为中心的对称小区间，以保证局部常数部分的奇核积分相消。由于 $g$ 可积，远离该点的积分无需另作无穷远主值处理。

## 78.2 Sokhotski–Plemelj 跳跃的实轴版本

**定理 78.1（非切向边界值）。** 若 $g$ 的一个选定代表在某个点 $x$ 附近满足 $|g(t)-g(x)|\le M|t-x|^\alpha$，其中 $\alpha>0$，则式（78.2）存在，且
$$
 C_{g,\pm}(x)
    =\frac1{2\pi i}\operatorname{pv}\int_{\mathbb R}
              \frac{g(t)}{t-x}\,dt\ \pm\ \frac12 g(x).
 \tag{78.3}
$$
这里的 $\pm$ 分别表示从上方或下方非切向接近：$z=x+h+i y$、$|h|\le A|y|$，$A$ 固定，$y\to0^\pm$。

**证明。** 取足够小的 $r>0$，写 $g(t)=g(x)\mathbf1_{|t-x|<r}+G(t)$。靠近 $x$ 时，$|G(t)|\le M|t-x|^\alpha$，所以在该局部区间内 $G(t)/(t-x)$ 绝对可积。在其余区域，分母绝对值有正下界，且 $G\in L^1(\mathbb R)$，故该商在整个实轴上绝对可积。常数项除以 $t-x$ 的对称主值为零，这已经证明式（78.2）存在。

在任何固定的非切向接近中，
$$
 |t-x|\le |t-x-h|+|h|\le(1+A)|t-z|.
$$
因此 $G(t)/(t-z)$ 的绝对值可由 $|G(t)|/|t-x|$ 的常数倍控制。根据支配收敛定理，其积分趋于 $\int G(t)/(t-x)\,dt$。只需再考察常数项。令 $s=t-x$，得到
$$
 \int_{-r}^r\frac{ds}{s-h-iy}
 =\frac12\log\frac{(r-h)^2+y^2}{(-r-h)^2+y^2}
       +i\int_{-r}^r\frac{y\,ds}{(s-h)^2+y^2}.
$$
当 $h,y\to0$ 时，实部趋于零；虚部对应的实系数由反正切函数积分计算，在 $y\to0^\pm$ 时分别趋于 $\pm\pi$。最后乘以 $g(x)/(2\pi i)$，即得式（78.3）。

特别地，
$$
 C_{g,+}(x)-C_{g,-}(x)=g(x),\qquad
 \frac{C_{g,+}(x)+C_{g,-}(x)}2
        =\frac1{2\pi i}\operatorname{pv}\int\frac{g(t)}{t-x}\,dt.
 \tag{78.4}
$$
例如若 $g$ 在某开区间附近为零，则该区间内的跳跃项全部为零；但是两侧的共同边界值仍可由区间之外的密度决定。

## 78.3 实值密度的 Poisson 积分与 Hilbert 变换

若 $g$ 为实值，且 $z=x+iy$、$y>0$，乘开式（78.1）的核得到
$$
 \operatorname{Re} C_g(x+iy)
       =\frac12\int_{\mathbb R}g(t)P_y(x-t)\,dt,\qquad
 P_y(s)=\frac1\pi\frac{y}{s^2+y^2}.
$$
其积分归一为一。若在所考虑的点 $x$ 还满足定理 78.1 的局部 Hölder 条件，则实部的非切向上侧极限为 $g(x)/2$，下侧为 $-g(x)/2$；而虚部两侧共有
$$
       \frac12 H g(x),\qquad
       H g(x)=\frac1\pi\,\operatorname{pv}\int_{\mathbb R}\frac{g(t)}{x-t}\,dt .
$$
此处 Hilbert 变换采用分母 $x-t$，与式（78.1）的分母 $t-z$ 次序相反。若改用相反的 Hilbert 变换符号约定，则相应的虚部公式亦须改变符号。

## 习题

<div data-mb-exercise="ch78-ex01">

**78.1** 取 $g=\mathbf1_{[-1,1]}$。对 $-1<x<1$ 求式（78.2）和两个边界值；再说明 $x>1$ 时是否会有跳跃。为什么不能把区间内部的公式不加处理地直接代入 $x=1$？

</div>

<div data-mb-exercise="ch78-ex02">

**78.2** 取 $g(t)=t\mathbf1_{[-1,1]}(t)$。计算 $x=0$ 处的两个边界值。没有跳跃是否意味着两侧极限都为零？

</div>

<div data-mb-exercise="ch78-ex03">

**78.3** 取 $g(t)=t^2\mathbf1_{[-1,1]}(t)$。对 $-1<x<1$，对 $t^2/(t-x)$ 作多项式除法，算出主值和边界值差。

</div>

<div data-mb-exercise="ch78-ex04">

**78.4** 在定理 78.1 的假设下若 $0<\alpha<1$，证明沿竖直线 $|C_g(x+iy)-C_{g,+}(x)|=O(y^\alpha)$ 当 $y\downarrow0$。对减去局部常数后的余项，用两个核的差，并在 $|t-x|=y$ 处分段。

</div>

<div data-mb-exercise="ch78-ex05">

**78.5** 对 $g=\mathbf1_{(0,1)}$，算出 $C_g(iy)$ 的实部和虚部，令 $y\downarrow0$。这个不连续点的例子如何说明定理里的局部控制不能不加区分地删去？

</div>

[本章习题解答](SOLUTIONS.md#第七十八章)
