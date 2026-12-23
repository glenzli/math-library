# 第十二章　振荡最剧烈时，为什么反而只剩几个点

上一章沿纤维做积分，发现投影回折点可以把一段光滑的曲线密度压成尖峰。现在换一种观测：在积分里给每个位置不同的相位，然后把整段的振动加在一起。频率越高，相邻位置的贡献通常越容易抵消；真正难以抵消的是相位在那附近几乎不动的点。不过这些点并非只提供大小，还各自带着一个由相位曲率决定的角度。同一个振幅，两处临界点能彼此增强，也可能彼此抵消。本章先精确算出二次振荡的系数，再把结果搬到一般的一维非退化临界点。

## 12.1 相位一直在变时，逐次消去

设 $a\in C_c^\infty(\mathbb R;\mathbb C)$，相位 $\phi$ 在 $\operatorname{supp}a$ 的邻域上光滑且实值，令
$$
I(\lambda)=\int_{\mathbb R}e^{i\lambda\phi(x)}a(x)\,dx,\qquad \lambda>0.
$$
记 $\lambda\to+\infty$；这里频率始终为正，反号相位需要保留在公式里。满足 $\phi'(x_*)=0$ 的 $x_*$ 称为相位的驻点；若 $\phi''(x_*)\ne0$，称该驻点非退化。

**命题 12.1（无驻点时任意阶衰减）。** 若 $\phi'$ 在 $\operatorname{supp}a$ 上处处非零，则对每个整数 $N\ge1$，存在与 $\lambda$ 无关的 $C_N$ 使
$$
|I(\lambda)|\le C_N\lambda^{-N}.
$$

**证明。** 在支撑的一片邻域里，$\phi'$ 与零有正距离。利用 $\partial_x e^{i\lambda\phi}=i\lambda\phi'e^{i\lambda\phi}$ 作分部积分，得
$$
I(\lambda)=-\frac{1}{i\lambda}
\int e^{i\lambda\phi(x)}\Big(\frac{a}{\phi'}\Big)'(x)\,dx.
$$
参与运算的振幅各次都光滑、紧支撑，且支撑不扩张（商在上述邻域内定义，再向外延零），无端点项。记 $T_\phi a=(a/\phi')'$，迭代后可以取 $C_N=\|T_\phi^N a\|_{L^1}$。若振幅改成有跳跃的硬窗，分部积分就可能给出端点项，不能沿用此结论。

## 12.2 二次相位的精确 Fourier 恒等式

用本书的约定 $\widehat b(\xi)=\int_{\mathbb R} b(y)e^{-iy\xi}\,dy$，反演系数为 $1/(2\pi)$。二次相位本身的积分不能当成绝对收敛的普通 Gaussian；先引入阻尼，再去掉它。

**命题 12.2（二次相位与 Fresnel 因子）。** 对 Schwartz 函数 $b$、$\sigma\in\{-1,1\}$ 和 $\lambda>0$，
$$
\int_{\mathbb R}e^{i\lambda\sigma y^2/2}b(y)\,dy=
\sqrt{\frac{2\pi}{\lambda}}\,e^{i\sigma\pi/4}\,
\frac{1}{2\pi}\int_{\mathbb R}
e^{-i\sigma\xi^2/(2\lambda)}\widehat b(\xi)\,d\xi .
$$
特别地，
$$
\int e^{i\lambda\sigma y^2/2}b(y)\,dy
=\sqrt{\frac{2\pi}{\lambda}}\,e^{i\sigma\pi/4}
\left[b(0)+\frac{i\sigma}{2\lambda}b''(0)+O(\lambda^{-2})\right].
$$
方括号中余项的绝对值不超过 $(16\pi\lambda^2)^{-1}\int |\xi|^4|\widehat b(\xi)|\,d\xi$。

**证明。** 先把左端振荡核乘以 $e^{-\epsilon y^2}$，其中 $\epsilon>0$。在这个积分里对 $b$ 作 Fourier 反演；由于 $e^{-\epsilon y^2}|\widehat b(\xi)|$ 在 $(y,\xi)$ 上可积，可以交换积分。令 $z=\epsilon-i\lambda\sigma/2$。内层积分是
$$
\int_{\mathbb R}e^{-z y^2+i y\xi}\,dy=\sqrt{\frac{\pi}{z}}e^{-\xi^2/(4z)},\qquad \operatorname{Re}z>0.
$$
在实数 $z>0$ 时，这是 Gaussian 的 Fourier 变换。左右两端对右半平面的 $z$ 全纯，所以恒等式延拓成立；平方根取在实数 $z>0$ 上为正的分支。因 $\operatorname{Re}(1/z)>0$，右端绝对值不超过 $\sqrt{2\pi/\lambda}$。于是当 $\epsilon\downarrow0$，左端由 $|b|$ 支配，右端由常数乘 $|\widehat b|$ 支配。此时 $z$ 的幅角趋于 $-\sigma\pi/2$，而 $1/(4z)\to i\sigma/(2\lambda)$，得到第一个公式。

在 Fourier 一侧展开 $e^{-i\sigma\xi^2/(2\lambda)}$，利用实数 $t$ 的不等式 $|e^{it}-1-it|\le t^2/2$，直接得到所列余项；常数项和二次矩分别由反演给出 $b(0)$ 与 $-b''(0)$。注意相位因子 $e^{i\sigma\pi/4}$ 与下一阶的 $i\sigma$ 源于不同的两步，不能省略任何一个。

## 12.3 一维驻相定理

**定理 12.3（非退化驻点的首项）。** 假设 $\phi'$ 在 $\operatorname{supp}a$ 上的全部零点为有限集合 $x_1,\ldots,x_m$，且 $\phi''(x_j)\ne0$。则
$$
I(\lambda)=\sqrt{\frac{2\pi}{\lambda}}
\sum_{j=1}^m
e^{i\lambda\phi(x_j)+i\pi\operatorname{sgn}(\phi''(x_j))/4}
\frac{a(x_j)}{\sqrt{|\phi''(x_j)|}}
+O(\lambda^{-3/2}).
$$
余项常数可随固定相位及振幅改变，不表示对临界点碰撞等参数变化一致。

**证明。** 在每个驻点旁用一个局部为 $1$ 的光滑窗，且使这些窗的支撑不相交；扣除各窗的部分没有驻点，由命题 12.1 任意阶衰减。在一个驻点 $x_*$ 邻域内，记 $\sigma=\operatorname{sgn}\phi''(x_*)$，写成
$$
\phi(x)=\phi(x_*)+(x-x_*)^2 h(x),\qquad h(x_*)=\phi''(x_*)/2.
$$
可用带积分余项的 Taylor 公式定义 $h$，因此它光滑；缩小窗后，$h$ 符号恒为 $\sigma$。置 $y=(x-x_*)\sqrt{2|h(x)|}$，这是局部光滑坐标，因 $y'(x_*)=\sqrt{|\phi''(x_*)|}>0$。此时 $\phi(x)=\phi(x_*)+\sigma y^2/2$。变换后的振幅是局部截断振幅乘 $dx/dy$，再延零成 $b\in C_c^\infty(\mathbb R)$，并满足
$$
b(0)=\frac{a(x_*)}{\sqrt{|\phi''(x_*)|}}.
$$
应用命题 12.2，局部贡献是 $e^{i\lambda\phi(x_*)}\sqrt{2\pi/\lambda}\,e^{i\sigma\pi/4}b(0)+O(\lambda^{-3/2})$。加总有限各项；无驻点部分取 $N=2$，即可并入所报余项。

**例 12.4（同样的振幅，驻点也会抵消）。** 对 $\phi(x)=x^3/3-x$，两个驻点在 $-1,1$，相位分别为 $2/3,-2/3$，二阶导数为 $-2,2$。若用偶振幅且 $a(1)=1$，首项便是
$$
2\sqrt{\pi/\lambda}\cos(2\lambda/3-\pi/4).
$$
因此即使两个驻点都落在窗口内，也不能宣称积分渐近等价于一个非振荡的常数乘 $\lambda^{-1/2}$。若把相位换成 $x^3/3-sx$ 并让 $s$ 变小，两个点会合成一个，此时不能靠定理 12.3 的固定相位余项保证近似；下一章专门处理这一过渡。

进一步阅读：[Evans 与 Zworski，Lectures on Semiclassical Analysis，第 3.4 节](https://math.mit.edu/classes/18.157/2017sp/semiclassicalEvansZworski.pdf)。

## 习题

<div data-mb-exercise="ch12-ex01">

**习题 12.1。** 设 $a\in C_c^\infty(\mathbb R)$ 支撑在 $[-1,1]$，$\phi_\alpha(x)=x+\alpha x^2$。给定 $0\le \alpha_*<1/2$，证明当 $|\alpha|\le\alpha_*$ 时，$I(\lambda)=O(\lambda^{-2})$ 的常数可以与 $\alpha$ 无关。

</div>

<div data-mb-exercise="ch12-ex02">

**习题 12.2。** 对二次相位 $y^2/2$，若光滑紧支撑振幅 $b$ 满足 $b(0)=0$、$b''(0)\ne0$，求积分的第一个非零项和余项阶数。

</div>

<div data-mb-exercise="ch12-ex03">

**习题 12.3。** 令 $\phi_\mu(x)=x^2+\mu x$，其中 $\mu\in\mathbb R$，$a\in C_c^\infty(\mathbb R)$ 固定。求首项并证明余项 $O(\lambda^{-3/2})$ 能对所有 $\mu$ 一致成立。

</div>

<div data-mb-exercise="ch12-ex04">

**习题 12.4。** 令 $\phi(x)=x^4/4-x^2/2$，振幅 $a$ 在 $-1,0,1$ 的邻域均等于 $1$ 且光滑紧支撑。求来自每个驻点的首项，并给出相加后的积分表达式。

</div>

<div data-mb-exercise="ch12-ex05">

**习题 12.5。** 把光滑振幅换成 $\mathbf 1_{[0,1]}$，相位取 $\phi(x)=x$。算出精确积分；用一个频率子序列证明它不是任意阶衰减。

</div>
