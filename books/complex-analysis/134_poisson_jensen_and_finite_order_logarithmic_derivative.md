# 第一百三十四章 Poisson–Jensen 公式与有限阶亚纯函数的对数导数引理

第132章的第一基本定理对每个固定目标值建立了邻近函数与积分计数函数之和的增长公式。为同时比较多个目标值，需引入导数并控制对数导数的邻近函数。由于 $f'/f$ 在零点及极点处可能有奇性，此处研究的是其对数正部的圆周平均，而非逐点上界。本章由 Poisson–Jensen 分解建立有限阶亚纯函数的对数导数引理，并证明估计对所有充分大的半径一致成立。

## 134.1 圆盘 Blaschke 分解与 Poisson–Jensen 公式

设 $f$ 是复平面上非恒定亚纯函数，取 $R>0$，使圆周 $|z|=R$ 不经过它的零、极点。对 $|a|<R$ 定义圆盘 Blaschke 因子
$$
B_{a,R}(z)=\frac{R(z-a)}{R^2-\overline a z}.
$$
该因子在闭圆盘的邻域内全纯，且唯一零点为 $a$，其重数为一。分母在闭盘内非零，且在圆周 $|z|=R$ 上满足 $|B_{a,R}(z)|=1$，此式可直接通过计算两侧模平方验证。当 $a=0$ 时，$B_{0,R}(z)=z/R$，故原点因子也包含在该公式中。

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
上述等式称为 Poisson–Jensen 公式，它给出圆盘内部任一非零非极点处的对数函数值。当 $z=0$ 且原点既非零点也非极点时，该式即普通 Jensen 公式。若 $z$ 为零点或极点，则两边须按相应的对数奇性理解。

## 134.2 对数导数的积分分解及核估计

因为 $h$ 在单连通盘内非零，存在全纯对数 $\log h$。其实部为 $\log|h|$，而 Schwarz 复积分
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
圆周上的对数函数连续且有界，积分核在圆盘的各紧子集上可作积分号下微分。另一方面，$B_{a,R}'/B_{a,R}=1/(z-a)+\overline a/(R^2-\overline a z)$，从而
$$
\begin{aligned}
\frac{f'(z)}{f(z)}={}&
\frac1{2\pi}\int_0^{2\pi}
\frac{2Re^{i\theta}}{(Re^{i\theta}-z)^2}\log|f(Re^{i\theta})|\,d\theta\\
&+\sum_j\left(\frac1{z-a_j}+\frac{\overline a_j}{R^2-\overline a_j z}\right)
-\sum_j\left(\frac1{z-b_j}+\frac{\overline b_j}{R^2-\overline b_j z}\right).
\end{aligned}
$$
这是亚纯函数恒等式，在相应非奇点处具有有限值。各简单分式的极点位置由零极点列表确定，重数亦由该列表计入。对 $|z|=r<R$，积分核的模不超过 $2R/(R-r)^2$，各全纯校正项的模不超过 $1/(R-r)$，因为当 $|a|<R$ 时，
$$
\frac{|a|}{|R^2-\overline a z|}\le\frac{R}{R^2-Rr}=\frac1{R-r}.
$$

## 134.3 圆周 Cauchy 核的分数阶矩估计

若零点恰在圆周上，函数 $1/(re^{i\theta}-a)$ 的绝对一阶矩未必存在。但对任意固定的 $0<\delta<1$，有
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
第一个不等式逐点成立，第二个不等式来自对数函数的凹性及 Jensen 不等式。因此控制分数阶矩即可得到对数正部的积分界，无需要求绝对一阶矩有限。

## 134.4 有限阶对数导数引理

**定理。** 若 $f$ 非恒定亚纯且存在 $\sigma>0,C>0$，使 $T(r,f)\le Cr^\sigma$ 对所有充分大 $r$ 成立，则
$$
\boxed{m(r,f'/f)=O_f(\log r)\qquad(r\to\infty).}
$$
这里的大 $O$ 常数对所有充分大的半径一致。此定理仅涉及有限阶亚纯函数，并不意味着任意无穷阶亚纯函数也满足相同的、无异常半径的对数估计。

证明：对充分大 $r\ge1$，在 $(2r,3r)$ 中取一个不经过零极点的 $R$。这样的 $R$ 存在，因为紧圆环内零极点只有限多个。记盘内零极点总数（按重数）为 $M_R$，并设
$$
L_R=\frac1{2\pi}\int_0^{2\pi}|\log|f(Re^{i\theta})||\,d\theta.
$$
由第132章，$m(R,f)+m(R,1/f)=L_R$，且两个倒数特征相差常数，故 $L_R\le 2T(R,f)+O_f(1)=O_f(r^\sigma)$。又当 $R<3r$ 时，每个半径 $R$ 内的极点在 $N(6r,f)$ 中均至少贡献 $\log2$（原点的极点计数项亦满足此界）；零点的贡献同理由 $N(6r,1/f)$ 控制。因此
$$
M_R\log 2\le N(6r,f)+N(6r,1/f)\le 2T(6r,f)+O_f(1)=O_f(r^\sigma).
$$
对 $z=re^{i\theta}$，由 134.2 的公式和 $R-r>r$、$R<3r$，得到
$$
|f'/f(z)|\le \frac{6L_R+M_R}{r}
+\sum_{a_j,b_j}\frac1{|z-c_j|},
$$
最后一和列出所有这些零、极点位置。设 $\delta\in(0,1)$，用非负数的次可加性 $(x+y)^\delta\le x^\delta+y^\delta$（对 $y>0$，函数 $t\mapsto(1+t)^\delta-1-t^\delta$ 在 $t>0$ 导数为 $\delta((1+t)^{\delta-1}-t^{\delta-1})<0$，且在 $t=0$ 为零；令 $t=x/y$ 即得，$y=0$ 时取等号），再用 134.3，
$$
\frac1{2\pi}\int|f'/f(re^{i\theta})|^\delta d\theta
\le \left(\frac{6L_R+M_R}{r}\right)^\delta+C_\delta M_Rr^{-\delta}.
$$
右端具有关于 $r$ 的固定幂增长上界，例如 $O_f(1+r^\sigma)$。再应用分数矩的对数 Jensen 不等式，得 $m(r,f'/f)=O_f(\log r)$。若圆周经过 $f'/f$ 的极点，则这些奇点构成角测度为零的有限点集；由统一 Cauchy 核分数矩界，上述积分仍有限，故无需排除相应的 $r$。证毕。

有限阶条件通常定义为 $\limsup_{r\to\infty}\log^+T(r,f)/\log r<\infty$，它正保证存在某个更大 $\sigma$ 使上面统一幂界成立。利用第132章的平移特征界，对每个固定 $a\in\mathbb C$，$f-a$ 同样有限阶，因此
$$
m\!\left(r,\frac{f'}{f-a}\right)=O_{f,a}(\log r).
$$
下一章将利用该估计建立多个目标值的联合邻近函数上界。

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
