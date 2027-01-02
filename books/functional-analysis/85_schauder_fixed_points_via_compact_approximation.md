# 第八十五章　Schauder 不动点定理与紧像的有限维近似

压缩映射原理利用距离收缩性证明不动点的存在唯一性及迭代收敛性。对于像相对紧的连续映射，可采用有限维近似及紧性论证证明不动点存在，而无需距离收缩条件。本章通过连续的凸组合近似及 Brouwer 定理证明 Schauder 不动点定理，并说明其结论的适用范围。

## 85.1 紧像的连续有限维近似

设 $X$ 为实 Banach 空间，$C\subset X$ 非空、闭且凸，连续映射 $T:C\to C$ 的像相对紧。记 $K=\overline{T(C)}\subset C$。对每个 $\varepsilon>0$，可选取 $y_1,\ldots,y_m\in K$，使 $K$ 被以这些点为中心的开 $\varepsilon$ 球覆盖。定义

$$
b_j(y)=(\varepsilon-\|y-y_j\|)_+,\qquad
P_\varepsilon(y)
=\frac{\sum_j b_j(y)y_j}{\sum_j b_j(y)}\quad(y\in K).
$$

由开球覆盖条件，对每个 $y\in K$ 存在 $j$ 使 $\|y-y_j\|<\varepsilon$，故 $\sum_j b_j(y)>0$。各权函数连续，因而 $P_\varepsilon$ 连续。其像包含于有限凸包 $C_\varepsilon=\operatorname{conv}\{y_1,\ldots,y_m\}\subset C$，而 $C_\varepsilon$ 是紧集（为有限维标准闭单纯形 $\{(a_j):a_j\ge0,\ \sum_j a_j=1\}$ 在线性映射 $(a_j)\mapsto\sum_j a_jy_j$ 下的像）。由三角不等式与每个非零权重对应的距离严格小于 $\varepsilon$，得到

$$
\|P_\varepsilon(y)-y\|
\le \frac{\sum_j b_j(y)\|y_j-y\|}{\sum_j b_j(y)}
<\varepsilon.
$$

直接选取最近网点一般不能保证选择映射连续。以上凸组合构造保证连续性，同时维持给定的近似误差界。

## 85.2 Schauder 不动点定理

**Schauder 不动点定理。** 在上述条件下，存在 $x\in C$ 使 $Tx=x$。

对固定 $\varepsilon$，$S_\varepsilon=P_\varepsilon T$ 将有限维紧凸集 $C_\varepsilon$ 连续地映到自身。由 Brouwer 定理，该映射存在不动点 $x_\varepsilon$，因而

$$
\|x_\varepsilon-Tx_\varepsilon\|
=\|P_\varepsilon(Tx_\varepsilon)-Tx_\varepsilon\|<\varepsilon.
$$

这里应用 Brouwer 定理的非空紧凸集形式。若已知的版本仅针对有限维闭球，可在凸集 $C_\varepsilon$ 的有限维仿射包内选取欧氏结构，并取包含它的欧氏闭球 $D$；若该仿射包只有一个点，结论直接成立。令 $\pi:D\to C_\varepsilon$ 为欧氏度量投影，它连续并在 $C_\varepsilon$ 上恒等。有限维空间的各范数等价，故 $S_\varepsilon\circ\pi$ 为闭球 $D$ 的连续自映射。其 Brouwer 不动点 $x$ 必在 $S_\varepsilon(C_\varepsilon)\subset C_\varepsilon$ 内，故 $\pi x=x$，即 $S_\varepsilon x=x$。

令 $\varepsilon_n\downarrow0$。因 $Tx_{\varepsilon_n}$ 在紧集 $K$ 内，一条子列收敛到 $x\in K$。残差界保证相应的 $x_{\varepsilon_n}$ 也趋于 $x$，再由 $T$ 连续得到 $Tx=x$。我们只用 $T(C)$ 的闭包紧，也就是 $T(C)$ 相对紧，而不是要求像本身或整个 $C$ 紧；$C$ 不必有界。若 $X$ 是复 Banach 空间，可以在证明中把它按实数看，范数与通常凸性没有改变。

## 85.3 紧性、闭性与凸性假设的必要性示例

在实 $\ell^2$ 的闭单位球 $B$ 上定义

$$
T(x_1,x_2,\ldots)=\bigl(\sqrt{1-\|x\|_2^2},x_1,x_2,\ldots\bigr).
$$

它连续且将 $B$ 映入单位球面。若 $Tx=x$，后续坐标给出 $x_{n+1}=x_n$；平方可和的常数序列只能为零，但 $Tx$ 始终范数一，矛盾。这里 $T(B)$ 只是有界：标准单位向量 $e_n$ 被移到 $e_{n+1}$，这些点没有收敛子列。有限维 Brouwer 的闭有界球想法不能在无限维不经紧性就原样使用。

闭性保证近似不动点的极限仍属于定义域，而凸性保证有限凸组合近似的取值属于定义域。若以 $C=(0,1]$ 代替闭区间，定义 $T(t)=t/2$；该定义域凸且像在实线中相对紧，但唯一可能的固定点 $0$ 不属于 $C$，故闭性不可省略。若以单位圆为非凸定义域，非平凡平面旋转为连续自映射且像紧，却不存在不动点。

## 85.4 不动点存在性与迭代收敛性的区别

取 $T(x)=1-x$（$x\in[0,1]$）。它满足 Schauder 的全部假设且唯一不动点为 $1/2$，但从任意 $x_0\ne1/2$ 开始迭代 $x_{n+1}=T(x_n)$，轨道在 $x_0$ 与 $1-x_0$ 两点间交替而不收敛。Schauder 的存在性结论既不蕴涵唯一性（如同一区间上的恒等映射），亦不蕴涵原迭代收敛。证明中的残差趋零来自一列不同近似映射的不动点。若希望获得迭代收敛性及具体误差界，通常需另加条件。

## 85.5 习题

<div data-mb-exercise="ch85-ex01">

用网点 $0,1$ 与 $\varepsilon=2/3$ 在 $K=[0,1]$ 构造85.1中的 $P_\varepsilon$。求 $P_\varepsilon(1/2)$ 与 $P_\varepsilon(1/6)$，判断该近似映射在网点之间是否恒等于原映射。

</div>

<div data-mb-exercise="ch85-ex02">

在 $X=C([0,1])$ 取闭球 $\|f\|_\infty\le2$，设

$$
(Tf)(t)=t\left(1+\tfrac12\int_0^1 f(s)\,ds\right).
$$

验证 Schauder 的条件，然后不用迭代直接找出它的所有不动点。

</div>

<div data-mb-exercise="ch85-ex03">

对85.3的移位构造，证明 $T$ 连续、各像向量的范数均为一、没有不动点，并构造像中向量列，计算不同项间的距离，以证明像不相对紧。

</div>

<div data-mb-exercise="ch85-ex04">

证明 Banach 空间中紧集 $K$ 的闭凸包仍紧。提示：先以有限网逼近凸组合中各向量，再利用相应有限维凸包的全有界性。

</div>

<div data-mb-exercise="ch85-ex05">

在 $\mathbb R^2$ 的单位圆上取 $T(x_1,x_2)=(-x_2,x_1)$。说明这一例满足 Schauder 定理的哪些假设、不满足何种假设，并证明其没有不动点。

</div>

[本章习题解答](SOLUTIONS.md#第八十五章)
