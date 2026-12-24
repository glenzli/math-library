# 第一百二十一章 Green 测度的精确维数与 Hausdorff 维数

第120章在一致膨胀的 Julia 集上把圆盘质量与点态 Lyapunov 指数联系起来。结合第116章的遍历指数恒等式，即可计算 Green 平衡测度的典型局部维数。为了将点态结论转化为几何结论，本章先建立测度局部维数与满测集 Hausdorff 维数的基本联系，再考察具体的连通及逃逸临界轨道例子。

## 121.1 满测集维数及局部质量判据

对平面 Borel 概率测度 $\nu$，定义其满测集 Hausdorff 维数为

$$
\dim_H\nu=\inf\{\dim_H E:E\text{ 为 Borel 集且 }\nu(E)=1\}.
$$

若存在 $s>0$ 使

$$
\lim_{r\downarrow0}\frac{\log\nu(B(x,r))}{\log r}=s
$$

对 $\nu$-几乎处处 $x$ 成立，则称其为精确维数测度（exact dimensional）。现在证明 $\dim_H\nu=s$。以下所有点限制在支撑中，以便圆盘质量为正。

取 $0<\epsilon<s$。对局部极限为 $s$ 的点，存在阈值，使更小 $r\in(0,1)$ 满足

$$
r^{s+\epsilon}\le\nu(B(x,r))\le r^{s-\epsilon}.
$$

按阈值分解成集合 $E_j=\{x\in\operatorname{supp}\nu:\ |x|\le j,\ \text{上述两界对 }0<r<1/j\text{ 成立}\}$。这些集合 Borel：对固定半径，球质量作为中心函数 Borel（事实上下半连续，由 Fatou 引理），只须对有理半径验证，随后用开球从下方递增极限延拓即可。并且 $\bigcup_j E_j$ 包含一个满测集。

## 121.2 下界：任何满测集不能太小

设 $B$ 为任意满测 Borel 集。因为 $\bigcup_j E_j$ 满测，存在 $j$ 使 $\nu(B\cap E_j)>0$。记此交集为 $A$，考虑任意有限或可数的小直径覆盖 $(U_i)$ 的 Hausdorff 外测度构造。可忽略与 $A$ 不交者；其余任取 $x_i\in U_i\cap A$，若 $0<\operatorname{diam}U_i<1/(2j)$，则 $U_i\subset B(x_i,2\operatorname{diam}U_i)$。直径为零的集合是单点，在 $A$ 内因上质量幂界没有原子。故

$$
0<\nu(A)\le\sum_i(2\operatorname{diam} U_i)^{s-\epsilon}.
$$

取覆盖下确界并让最大直径趋零，可得 $\mathcal H^{s-\epsilon}(A)>0$，故 $\dim_H B\ge s-\epsilon$。令 $\epsilon\to0$ 得下界 $\dim_H\nu\ge s$。

## 121.3 上界：典型点可由有限小圆盘经济覆盖

固定 $j$，取 $0<r<1/j$，在有界集合 $E_j$ 内选极大 $r$-分离点集（相异点距离至少 $r$）。有限性来自平面中不交半径 $r/2$ 圆盘的面积界；可用逐次加入直到停止构造。半径 $r/2$ 开球彼此不交，由下质量幂界，每个这样的球质量至少 $(r/2)^{s+\epsilon}$。因此点数 $N_r\le(2/r)^{s+\epsilon}$。极大性使半径 $r$ 开球覆盖 $E_j$。对任意 $t>s+\epsilon$，覆盖的 Hausdorff 代价为

$$
N_r(2r)^t\le 2^{s+\epsilon+t}r^{t-s-\epsilon}\longrightarrow0.
$$

所以 $\dim_H E_j\le s+\epsilon$，可数并也具有该维数上界，且其测度为一。取 $\epsilon$ 趋零得到上界 $\dim_H\nu\le s$。结合下界得等式。

这个上界证明并不依赖 $E_j$ 有正测度：只要给定某个有界点集在充分小的球上有统一下质量幂界，就能获得其维数上界。由按半径阈值与有界范围的可数分解，任意点态局部维数恰为 $t>0$ 的集合（包含于支撑）具有 Hausdorff 维数至多 $t$，即使该水平集的测度为零。

## 121.4 一致膨胀多项式的 Green 测度维数

回到第120章假设，$p$ 次数 $d$、Julia 集一致膨胀。第116章证明 Green 测度 $\mu$ 几乎处处具有 Lyapunov 指数

$$
\chi_\mu=\log d+\sum_{p'(c)=0}G(c)
$$

（临界点按重数计），而第120.4节给出局部维数 $\log d/\chi_\mu$。所以 $\mu$ 精确维数成立，并且

$$
\boxed{\dim_H\mu=\frac{\log d}{\log d+\sum_cG(c)}\le1.}
$$

等号当且仅当全部临界点的轨道有界。在一致膨胀条件下，这也等价于填充 Julia 集连通（用此前的连通性判据）。这里维数针对平衡测度，而非整个 Julia 集；只能立即推出 $\dim_H J\ge\dim_H\mu$，不能从这条公式推出两者相等。对于非一致膨胀多项式，本章给出的证明尚不足以验证同样结论，不能将其作为无条件结果使用。

例如 $p(z)=z^d$ 的 Julia 集是单位圆，所有临界点为零且不逃逸，故测度维数为一，恰等于圆的 Hausdorff 维数。另取实数 $c\ge3$，$p(z)=z^2-c$，令

$$
\beta=\frac{1+\sqrt{1+4c}}2,\qquad \beta^2=\beta+c .
$$

若 $|z|>\beta$，则 $|p(z)|\ge |z|^2-c>|z|$，迭代走向无穷（否则有限递增极限 $L>\beta$ 将违背 $L\ge L^2-c$）。所以 $K\subset\{|z|\le\beta\}$。对于 $z\in J$，$p(z)\in J$，故 $|z|^2\ge c-|p(z)|\ge c-\beta$。因此

$$
|p'(z)|\ge2\sqrt{c-\beta}>1.
$$

最后不等式在 $c=3$ 已成立，而 $c-\beta$ 关于 $c\ge3$ 严格递增（导数为 $1-1/\sqrt{1+4c}>0$）。临界点零经一步到 $-c$，因 $c>\beta$ 逃逸，所以 $G(0)>0$。一致膨胀得到直接验证，故此族的 Green 测度维数为 $\log2/(\log2+G(0))<1$。

## 习题

<div data-mb-exercise="ch121-ex01">

证明固定半径的开球质量函数 $x\mapsto\nu(B(x,r))$ 下半连续，并详细说明为何可由有理半径的两条幂界推出全部实半径的幂界。

</div>
<div data-mb-exercise="ch121-ex02">

设有界点集 $E$ 的每个点都满足 $\nu(B(x,r))\ge C r^\alpha$（$0<r<r_0$），其中 $C,\alpha,r_0>0$ 与点无关。证明对充分小 $r$，$E$ 可由不超过 $C^{-1}(2/r)^\alpha$ 个半径 $r$ 圆盘覆盖。

</div>
<div data-mb-exercise="ch121-ex03">

对 $p(z)=z^2-3$，写出 $\beta$ 及一致导数膨胀的一个严格下界，证明 Green 测度维数严格小于一，无需数值计算 $G(0)$。

</div>
<div data-mb-exercise="ch121-ex04">

设 $A(z)=az+b$（$a\ne0$），证明任意精确维数测度 $\nu$ 的仿射推前 $A_\#\nu$ 具有相同精确维数。应用于一致膨胀多项式的仿射共轭。

</div>
<div data-mb-exercise="ch121-ex05">

在第120章假设下，令 $E_\ell$ 为每步 Lyapunov 指数存在且等于 $\ell>0$ 的点集。证明 $\dim_H E_\ell\le \log d/\ell$；当 $\ell=\chi_\mu$ 时，两者相等。

</div>

[本章习题解答](SOLUTIONS.md#第一百二十一章)
