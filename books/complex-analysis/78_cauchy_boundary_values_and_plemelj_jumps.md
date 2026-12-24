# 第七十八章　Cauchy 积分从两侧靠近实轴时，哪一项会跳变

把实轴上的密度放进 Cauchy 核，实轴上方和下方都会得到全纯函数。但这两个函数不一定能拼在一起：在稍微光滑的一点，两侧读到的平均由奇异主值决定，两侧的差却恰好等于原密度。要看见精确的符号与系数，只需在求值点附近减去一个局部常数，然后分别处理可积的余项与这个能直接算出的常数项。

## 78.1 变换与对称主值

设 $g\in L^1(\mathbb R)$，允许复值。对 $z\notin\mathbb R$ 定义
$$
           C_g(z)=\frac{1}{2\pi i}\int_{\mathbb R}\frac{g(t)}{t-z}\,dt.
 \tag{78.1}
$$
固定上半平面或下半平面的紧子集时，分母与零有一致距离，因而可在积分号内求复导数；所以 $C_g$ 在两个半平面各自全纯。定义在 $x$ 处的主值为
$$
 \operatorname{pv}\int_{\mathbb R}\frac{g(t)}{t-x}\,dt
 =\lim_{\varepsilon\downarrow0}
           \int_{|t-x|>\varepsilon}\frac{g(t)}{t-x}\,dt,
 \tag{78.2}
$$
若该极限存在。删去的小段须以 $x$ 为中心；这一点对常数密度的奇部分正好抵消是关键。远处没有新的积分问题，因为 $g$ 全局可积。

## 78.2 Sokhotski–Plemelj 跳跃的实轴版本

**定理 78.1（非切向边界值）。** 若在某个点 $x$ 附近 $|g(t)-g(x)|\le M|t-x|^\alpha$，其中 $\alpha>0$，则式（78.2）存在，且
$$
 C_{g,\pm}(x)
    =\frac1{2\pi i}\operatorname{pv}\int_{\mathbb R}
              \frac{g(t)}{t-x}\,dt\ \pm\ \frac12 g(x).
 \tag{78.3}
$$
这里的 $\pm$ 分别表示从上方或下方非切向接近：$z=x+h+i y$、$|h|\le A|y|$，$A$ 固定，$y\to0^\pm$。

**证明。** 取足够小的 $r>0$，写 $g(t)=g(x)\mathbf1_{|t-x|<r}+G(t)$。靠近 $x$ 时，$|G(t)|\le M|t-x|^\alpha$，所以 $G(t)/(t-x)$ 可积。常数项除以 $t-x$ 的对称主值为零，这已经证明式（78.2）存在。

在任何固定的非切向接近中，
$$
 |t-x|\le |t-x-h|+|h|\le(1+A)|t-z|.
$$
因此 $G(t)/(t-z)$ 由一个常数倍的 $|G(t)|/|t-x|$ 支配，积分由支配收敛趋向极限 $\int G(t)/(t-x)\,dt$。只余常数项。令 $s=t-x$，则
$$
 \int_{-r}^r\frac{ds}{s-h-iy}
 =\frac12\log\frac{(r-h)^2+y^2}{(-r-h)^2+y^2}
       +i\int_{-r}^r\frac{y\,ds}{(s-h)^2+y^2}.
$$
实部在 $h,y\to0$ 时为零极限；虚部的实系数由反正切积分算出，当 $y\to0^\pm$ 趋于 $\pm\pi$。最后乘 $g(x)/(2\pi i)$，即得式（78.3）。

特别地，
$$
 C_{g,+}(x)-C_{g,-}(x)=g(x),\qquad
 \frac{C_{g,+}(x)+C_{g,-}(x)}2
        =\frac1{2\pi i}\operatorname{pv}\int\frac{g(t)}{t-x}\,dt.
 \tag{78.4}
$$
例如同一条实轴上，若 $g$ 在某段附近为零，跳跃在那里消失；但两侧的共同值可以受到远处密度的影响。

## 78.3 实密度时，Poisson 平均与共轭读数各管一部分

若 $g$ 为实值，且 $z=x+iy$、$y>0$，乘开式（78.1）的核得到
$$
 \operatorname{Re} C_g(x+iy)
       =\frac12\int_{\mathbb R}g(t)P_y(x-t)\,dt,\qquad
 P_y(s)=\frac1\pi\frac{y}{s^2+y^2}.
$$
其积分归一为一。于是实部的上侧极限为 $g(x)/2$，下侧为 $-g(x)/2$；而虚部两侧共有
$$
       \frac12 H g(x),\qquad
       H g(x)=\frac1\pi\,\operatorname{pv}\int_{\mathbb R}\frac{g(t)}{x-t}\,dt .
$$
注意这里 Hilbert 变换的分母为 $x-t$，与式（78.1）中的 $t-z$ 次序相反。若交换分母约定，就要同时改变虚部的符号。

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
