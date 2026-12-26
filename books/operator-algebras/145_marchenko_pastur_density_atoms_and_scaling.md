# 第一百四十五章　Marchenko–Pastur 分布的密度、原子和缩放

自由 Poisson 测度已通过自由投影的极限得到严格存在性和紧支撑唯一性，但其外形仍然未知。本章从解析 R 变换求出 Cauchy 变换的二次方程，借助无穷远渐近行为选定唯一的解析分支，再通过 Cauchy 反演得到密度与零点原子。尤其当强度小于一时分布保留零处的点质量，当强度等于一时密度在支撑左端出现可积奇性，却不具有零点原子。最后说明尺度改变与常用的 Marchenko–Pastur 参数约定如何互相转换。

## 145.1　解析方程及根的选择

固定 $\lambda>0$，设 $\pi_\lambda$ 为上一章构造的紧支撑自由 Poisson 测度，记
$$
G(z)=\int_{\mathbb R}\frac{d\pi_\lambda(t)}{z-t},\qquad
a=(1-\sqrt\lambda)^2,\quad b=(1+\sqrt\lambda)^2.
$$
这里 $0\le a<b$。在上半平面 $\mathbb H=\{z:\operatorname{Im}z>0\}$ 取
$$
S(z)=\sqrt{z-a}\sqrt{z-b},
$$
两个平方根均取辐角在 $(0,\pi/2)$ 的解析根，即对上半平面内的数取其主平方根。它们在 $\mathbb H$ 上均无零点。

**定理 145.1（Cauchy 变换的显式公式）。** 对所有 $z\in\mathbb H$，
$$
G(z)=\frac{z+1-\lambda-S(z)}{2z}.
\tag{145.1}
$$

**证明。** 在充分大的 $|z|$ 且 $z\in\mathbb H$ 内，解析 R 变换反演给
$$
z=\frac1{G(z)}+\frac{\lambda}{1-G(z)}.
$$
消去分母得到
$$
zG(z)^2+(\lambda-1-z)G(z)+1=0.
\tag{145.2}
$$
因 $G$ 在上半平面解析，左侧也解析且在非空开集为零，故由恒等定理 (145.2) 在整个 $\mathbb H$ 成立。

判别式为
$$
(z+1-\lambda)^2-4z
=z^2-2(1+\lambda)z+(1-\lambda)^2=(z-a)(z-b).
$$
两个解析候选为 $G_\pm(z)=(z+1-\lambda\pm S(z))/(2z)$。沿 $z=iy$、$y\to+\infty$，$S(z)/z\to1$：每个主平方根与 $\sqrt{z}$ 的比值趋一。因此 $G_+(iy)\to1$ 而 $G_-(iy)\to0$。真实 $G(iy)$ 满足 $|G(iy)|\le1/y$，故对充分大 $y$ 必等于 $G_-(iy)$。真实 $G$ 与 $G_-$ 的解析差在一段虚轴上取零，有内点聚点，由恒等定理知两者在 $\mathbb H$ 上完全相等。证毕。

当 $x\in\mathbb R$ 且 $x\ne a,b$ 时，上半平面的边界值由根的辐角直接给出：
$$
S(x+i0)=
\begin{cases}
-\sqrt{(a-x)(b-x)},&x<a,\\
i\sqrt{(x-a)(b-x)},&a<x<b,\\
\sqrt{(x-a)(x-b)},&x>b.
\end{cases}
\tag{145.3}
$$
要注意左端区间的实根为负，这是选择正确解析分支的关键，不能把三段都取非负实平方根。

## 145.2　Cauchy 反演与原子识别

下面给出本章实际需要的反演性质，不将某个边界值直接等同于密度而不排除奇异测度。

**引理 145.2（原子与区间反演）。** 对任意实概率测度 $\mu$ 及其 Cauchy 变换 $G_\mu$，有
$$
\mu(\{x\})=\lim_{y\downarrow0}iy\,G_\mu(x+iy).
\tag{145.4}
$$
如果 $u<v$ 且 $\mu(\{u\})=\mu(\{v\})=0$，则
$$
\mu((u,v))=\lim_{y\downarrow0}
-\frac1\pi\int_u^v\operatorname{Im}G_\mu(x+iy)\,dx.
\tag{145.5}
$$

**证明。** 原子公式中
$$
iy\,G_\mu(x+iy)=\int\frac{iy}{x-t+iy}\,d\mu(t).
$$
积分核绝对值不超过一，且当 $t\ne x$ 时趋零、当 $t=x$ 时恒为一，支配收敛立即得到 (145.4)。

对于区间公式，
$$
-\operatorname{Im}G_\mu(x+iy)=\int\frac{y}{(x-t)^2+y^2}\,d\mu(t).
$$
该核非负，由 Tonelli 定理可交换积分。内部积分为
$$
\frac1\pi\int_u^v\frac{y\,dx}{(x-t)^2+y^2}
=\frac1\pi\left(
\arctan\frac{v-t}{y}-\arctan\frac{u-t}{y}\right).
$$
它位于零和一之间，当 $y\downarrow0$ 时在 $(u,v)$ 上趋一，在区间外趋零，端点趋 $1/2$。端点无原子的假设消去两个端点的贡献，支配收敛得到 (145.5)。证毕。

**推论 145.3（连续边界值的密度判别）。** 若在开区间 $I$ 内 $G_\mu$ 从上半平面连续延拓到每个实点（只需要连续，不要求全复解析），则 $\mu$ 在 $I$ 上绝对连续，密度为 $-\operatorname{Im}G_\mu(x+i0)/\pi$。

**证明。** 任意 $x\in I$ 处 $G_\mu(x+iy)$ 有界，(145.4) 表明无原子。在每个紧子区间 $[u,v]\subset I$，连续延拓使边界收敛一致（利用紧区间附近连续性及有限覆盖）。所以 (145.5) 可以直接换入边界极限，证明开子区间测度等于连续密度函数的积分。该等式在所有紧子区间的开区间成立，两种局部有限 Borel 测度由这些区间值唯一决定（再以可数紧子区间穷尽 $I$），故整个 $I$ 上绝对连续。证毕。

## 145.3　密度与全部原子

**定理 145.4（自由 Poisson 的 Marchenko–Pastur 公式）。** 当 $\lambda>0$，
$$
d\pi_\lambda(x)
=(1-\lambda)_+\,d\delta_0(x)
+\frac{\sqrt{(b-x)(x-a)}}{2\pi x}
\mathbf1_{(a,b)}(x)\,dx,
\tag{145.6}
$$
其中 $(r)_+=\max(r,0)$。当 $\lambda=0$，$\pi_0=\delta_0$，应与上式的正强度情形分开理解。

**证明。** 对实数 $x\ne0,a,b$，(145.1)–(145.3) 给出连续的上半平面边界值。在 $(a,b)$ 内，$x>0$，故
$$
-\frac1\pi\operatorname{Im}G(x+i0)
=\frac{\sqrt{(b-x)(x-a)}}{2\pi x}.
$$
在其余不包含 $0,a,b$ 的区间上边界值为实数，密度为零。推论 145.3 因此完全识别了这些开区间上的测度，剩余的测度只能集中在有限集合 $\{0,a,b\}$，每个点的质量可由 (145.4) 确定。

在 $b>0$ 处 $S$ 趋零且 $G$ 有界，因此无原子。如果 $a>0$（即 $\lambda\ne1$），同样 $G$ 在 $a$ 处有界，故无原子。在零处直接计算
$$
\pi_\lambda(\{0\})=
\lim_{y\downarrow0}\frac{iy+1-\lambda-S(iy)}{2}.
$$
若 $\lambda\ne1$，零在 $a$ 左侧，(145.3) 给 $S(i0)=-\sqrt{ab}=-|1-\lambda|$；若 $\lambda=1$，$a=0$ 且 $S(iy)\to0$，同样等式成立。总得
$$
\pi_\lambda(\{0\})=\frac{1-\lambda+|1-\lambda|}{2}=(1-\lambda)_+.
$$
这样也处理了 $a=0$ 的端点情形。整个测度已由开区间密度和这三个点覆盖，故无遗漏的奇异连续分量。证毕。

上式密度在区间内部处处为正。当 $\lambda>1$ 时支撑正好为 $[a,b]$；当 $\lambda=1$ 时为 $[0,4]$；当 $0<\lambda<1$ 时为 $\{0\}\cup[a,b]$。其连续部分质量为 $\min(\lambda,1)$，由总概率质量一与零处原子质量得到。$\lambda=1$ 时密度在零附近为
$$
\frac{\sqrt{(4-x)x}}{2\pi x}
\sim\frac{1}{\pi\sqrt x},
$$
这一可积发散与零处有原子是两种不同现象。

## 145.4　尺度及另一常见参数约定

令 $D_c\mu$ 表示将测度经 $t\mapsto ct$ 推前，其中 $c>0$。由命题 143.2，
$$
R_{D_c\pi_\lambda}(w)=\frac{\lambda c}{1-cw}.
$$
若 $\lambda>0$，其支撑端点改为 $ca,cb$，零处原子质量不变，连续密度为
$$
f_{\lambda,c}(x)=\frac{\sqrt{(cb-x)(x-ca)}}{2\pi c x}
\mathbf1_{(ca,cb)}(x).
$$
这是由推前的密度换元 $f_{\lambda,c}(x)=c^{-1}f_{\lambda,1}(x/c)$ 得到。

随机矩阵文献也常用均值一、参数 $r>0$ 的 Marchenko–Pastur 测度
$$
\operatorname{MP}_r=D_r\pi_{1/r}.
$$
它的累积量为 $\kappa_k=r^{k-1}$，R 芽为 $1/(1-rw)$。两支撑端为 $A_r=(1-\sqrt r)^2$ 与 $B_r=(1+\sqrt r)^2$，因此
$$
d\operatorname{MP}_r(x)
=(1-1/r)_+\,d\delta_0(x)
+\frac{\sqrt{(B_r-x)(x-A_r)}}{2\pi r x}
\mathbf1_{(A_r,B_r)}(x)\,dx.
$$
这里原子出现的条件是 $r>1$，与强度参数 $\lambda<1$ 恰是互为倒数后的一致结论。当前论证给出自由概率中的分布公式，并未直接证明某类随机矩阵的经验谱一定收敛到它；那需要额外的随机矩阵极限定理。

## 习题

[查看本章题解](SOLUTIONS.md#第一百四十五章)

<div data-mb-exercise="ch145-ex01">

**练习 145.1（分支与首项）。** 证明 $S(z)^2=z^2-2(1+\lambda)z+(1-\lambda)^2$，沿正虚轴展开到常数项和 $z^{-1}$ 项，验证 (145.1) 的前两项为 $z^{-1}+\lambda z^{-2}$。

</div>

<div data-mb-exercise="ch145-ex02">

**练习 145.2（大小强度）。** 对 $\lambda=1/4,1,4$，分别求自由 Poisson 测度的精确支撑、零点原子质量和连续部分质量。

</div>

<div data-mb-exercise="ch145-ex03">

**练习 145.3（强度一的密度归一化）。** 直接通过代换 $x=4\sin^2\theta$ 验证 $\pi_1$ 的连续密度积分为一，并求其一阶矩。

</div>

<div data-mb-exercise="ch145-ex04">

**练习 145.4（均值一约定）。** 对 $r=9/4$ 的 $\operatorname{MP}_r$，求其支撑、零处原子质量、均值与方差。

</div>

<div data-mb-exercise="ch145-ex05">

**练习 145.5（密度的端点行为）。** 当 $\lambda>0,\lambda\ne1$ 时，证明密度在 $a,b$ 两端各按距离的平方根趋零，并写出相应的首项系数；说明为何强度一左端不能用同一公式。

</div>
