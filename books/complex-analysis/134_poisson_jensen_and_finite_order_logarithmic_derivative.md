# 第一百三十四章 Poisson–Jensen 公式与有限阶的对数导数引理

第132章的第一基本定理逐个目标值比较邻近函数与积分计数。如果要同时比较若干不同值，导数将成为连接多个邻近项的共同工具。困难是 $f'/f$ 可能在每一个零点、极点处具有奇性；我们需要控制的是它在圆周上的对数正部平均，而不是点态最大值。本章从 Poisson–Jensen 分解出发，建立有限阶亚纯函数的对数导数引理，且证明不需要排除任何趋于无穷的半径。

## 134.1 圆盘内的零极点分解

设 $f$ 是复平面上非恒定亚纯函数，取 $R>0$，使圆周 $|z|=R$ 不经过它的零、极点。对 $|a|<R$ 定义圆盘 Blaschke 因子
$$
B_{a,R}(z)=\frac{R(z-a)}{R^2-\overline a z}.
$$
它在闭盘邻域全纯，仅在 $a$ 有一个零点；分母在盘内不消失，且在圆周 $|z|=R$ 时 $|B_{a,R}(z)|=1$。最后一点由两侧平方模的直接展开验证。$a=0$ 时 $B_{0,R}(z)=z/R$，所以原点也自然纳入同一公式。

设 $a_j,b_j$ 分别为开盘内全部零极点，按重数计，并写
$$
h(z)=f(z)\frac{\prod_j B_{b_j,R}(z)}{\prod_j B_{a_j,R}(z)}.
$$
通过可去奇性延拓，$h$ 在闭盘附近全纯且不消失，$|h|=|f|$ 于圆周。$\log|h|$ 调和，由圆盘 Poisson 公式，对 $|z|<R$（且 $f(z)$ 非零非极点），
$$
\begin{aligned}
\log|f(z)|={}&\frac1{2\pi}\int_0^{2\pi}
\operatorname{Re}\frac{Re^{i\theta}+z}{Re^{i\theta}-z}\,
\log|f(Re^{i\theta})|\,d\theta\\
&+\sum_j\log|B_{a_j,R}(z)|-\sum_j\log|B_{b_j,R}(z)|.
\end{aligned}
$$
这就是 Poisson–Jensen 公式。它是在圆盘任意点的局部值表达；当 $z=0$ 且原点不是零极点时退化为普通 Jensen 关系。若 $z$ 恰为零、极点，可通过相应的对数奇性理解而非强行取有限值。

## 134.2 对数导数的精确公式

因为 $h$ 在单连通盘内非零，存在全纯对数 $\log h$。其实际部为 $\log|h|$，而 Schwartz 复积分
$$
\frac1{2\pi}\int_0^{2\pi}\frac{Re^{i\theta}+z}{Re^{i\theta}-z}
\log|f(Re^{i\theta})|\,d\theta
$$
与它的实部相同，故两者只差一个纯虚常数。微分后得到
$$
\frac{h'(z)}{h(z)}
=\frac1{2\pi}\int_0^{2\pi}
\frac{2Re^{i\theta}}{(Re^{i\theta}-z)^2}\log|f(Re^{i\theta})|\,d\theta .
$$
圆周对数是连续有界函数，核在盘内紧子集可逐项微分。另一方面 $B_{a,R}'/B_{a,R}=1/(z-a)+\overline a/(R^2-\overline a z)$，所以
$$
\begin{aligned}
\frac{f'(z)}{f(z)}={}&
\frac1{2\pi}\int_0^{2\pi}
\frac{2Re^{i\theta}}{(Re^{i\theta}-z)^2}\log|f(Re^{i\theta})|\,d\theta\\
&+\sum_j\left(\frac1{z-a_j}+\frac{\overline a_j}{R^2-\overline a_j z}\right)
-\sum_j\left(\frac1{z-b_j}+\frac{\overline b_j}{R^2-\overline b_j z}\right).
\end{aligned}
$$
这是亚纯函数恒等式，在不经过其奇点的位置成立。每个简单分式的奇性都很明确，并且重数已由列表记录。对于 $|z|=r<R$，积分核的模不超过 $2R/(R-r)^2$，而各光滑校正项的模不超过 $1/(R-r)$，因为 $|a|<R$ 时
$$
\frac{|a|}{|R^2-\overline a z|}\le\frac{R}{R^2-Rr}=\frac1{R-r}.
$$

## 134.3 圆周 Cauchy 核的分数矩

我们不能希望 $1/(re^{i\theta}-a)$ 在零点恰位于圆周时有有限的绝对一阶平均。但对任意固定 $0<\delta<1$，
$$
\frac1{2\pi}\int_0^{2\pi}|re^{i\theta}-a|^{-\delta}d\theta
\le C_\delta r^{-\delta}
$$
对所有 $a\in\mathbb C$、$r>0$ 成立。证明：利用旋转和平移角度，将 $a/r$ 化为非负实数 $\rho$。若 $\rho<1/2$ 或 $\rho>2$，由反向三角不等式距离 $|e^{i\theta}-\rho|$ 至少 $1/2$。若 $1/2\le\rho\le2$，
$$
|e^{i\theta}-\rho|^2=(1-\rho)^2+4\rho\sin^2(\theta/2)\ge2\sin^2(\theta/2).
$$
因此积分至多为常数倍 $\int_0^{2\pi}|\sin(\theta/2)|^{-\delta}d\theta$，它有限，因为端点的奇性阶为 $\delta<1$。乘回 $r^{-\delta}$ 即证。

另一个需要的简单估计为：若 $u\ge0$ 是可测函数、$\int u^\delta<\infty$（圆周采用归一化角度测度），则
$$
\int\log^+ u\le\frac1\delta\int\log(1+u^\delta)
\le\frac1\delta\log\left(1+\int u^\delta\right).
$$
第一步点态成立，第二步为对数的凹性 Jensen。这是为何只需控制分数矩，而不需圆周上的绝对一阶积分。

## 134.4 有限阶对数导数引理

**定理。** 若 $f$ 非恒定亚纯且存在 $\sigma>0,C>0$，使 $T(r,f)\le Cr^\sigma$ 对所有充分大 $r$ 成立，则
$$
\boxed{m(r,f'/f)=O_f(\log r)\qquad(r\to\infty).}
$$
这里大 $O$ 对所有充分大半径一致。这是有限阶情形的对数导数引理；不预先声称任意无穷阶亚纯函数都满足同样无异常半径条件的对数估计。

证明：对充分大 $r\ge1$，在 $(2r,3r)$ 中取一个不经过零极点的 $R$。这样的 $R$ 存在，因为紧圆环内零极点只有限多个。记盘内零极点总数（按重数）为 $M_R$，并设
$$
L_R=\frac1{2\pi}\int_0^{2\pi}|\log|f(Re^{i\theta})||\,d\theta.
$$
由第132章 $m(R,f)+m(R,1/f)=L_R$，且倒数特征相差常数，故 $L_R\le 2T(R,f)+O_f(1)=O_f(r^\sigma)$。又 $R<3r$ 时，各半径 $R$ 内极点在 $N(6r,f)$ 中至少贡献 $\log2$（原点单独项也是如此）；零点同理用 $N(6r,1/f)$。因此
$$
M_R\log 2\le N(6r,f)+N(6r,1/f)\le 2T(6r,f)+O_f(1)=O_f(r^\sigma).
$$
对 $z=re^{i\theta}$，由 134.2 的公式和 $R-r>r$、$R<3r$，得到
$$
|f'/f(z)|\le \frac{6L_R+M_R}{r}
+\sum_{a_j,b_j}\frac1{|z-c_j|},
$$
最后一和列出所有这些零、极点位置。设 $\delta\in(0,1)$，用非负数的次可加性 $(x+y)^\delta\le x^\delta+y^\delta$（可从 $x^\delta$ 的单调导数或凹性推导），再用 134.3，
$$
\frac1{2\pi}\int|f'/f(re^{i\theta})|^\delta d\theta
\le \left(\frac{6L_R+M_R}{r}\right)^\delta+C_\delta M_Rr^{-\delta}.
$$
右侧由固定的 $r$ 幂次控制，例如 $O_f(1+r^\sigma)$ 就足够。最后用分数矩的对数 Jensen 界得到 $m(r,f'/f)=O_f(\log r)$。若圆周经过个别 $f'/f$ 的极点，它们是零测点，分数矩积分仍有定义，已由均匀 Cauchy 核界控制，故无需剔除这些 $r$。证毕。

有限阶条件通常定义为 $\limsup_{r\to\infty}\log^+T(r,f)/\log r<\infty$，它正保证存在某个更大 $\sigma$ 使上面统一幂界成立。利用第132章的平移特征界，对每个固定 $a\in\mathbb C$，$f-a$ 同样有限阶，因此
$$
m\!\left(r,\frac{f'}{f-a}\right)=O_{f,a}(\log r).
$$
这是下一章将对多个目标值同时调用的主要输入。

## 习题

<div data-mb-exercise="ch134-ex01">

证明有零极点的圆盘 Blaschke 分解，并推导任意内点的 Poisson–Jensen 公式。

</div>
<div data-mb-exercise="ch134-ex02">

由非零剩余因子的全纯对数推导对数导数公式，核对两个核的上界及零、极点项的相反符号。

</div>
<div data-mb-exercise="ch134-ex03">

严格证明圆周 Cauchy 核的统一分数矩估计及由分数矩控制对数正部平均的 Jensen 界，说明 $\delta=1$ 失败的原因。

</div>
<div data-mb-exercise="ch134-ex04">

完整证明有限阶对数导数引理，包括选择 $R$、积分计数控制实际点数和半径无异常集的理由。

</div>
<div data-mb-exercise="ch134-ex05">

证明任意固定 $a$ 的 $f'/(f-a)$ 邻近估计，并核对 $f(z)=e^{z^d}$（整数 $d\ge1$）的特征与对数导数的具体增长。

</div>

[本章习题解答](SOLUTIONS.md#第一百三十四章)
