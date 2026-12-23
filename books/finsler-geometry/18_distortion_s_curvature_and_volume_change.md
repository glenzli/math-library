# 第十八章　沿同一条测地线，方向体积为何还会改变

第七章比较了两种底空间体积。即使选好其中一种体积，沿每个速度方向线性化动能时，还会得到一个随方向变化的内积体积。走在测地线上，速度的 Finsler 长度始终不变，这两份体积的比值却仍可能变化。先定义这一比值，再从 Legendre 变换和 Hamilton 流推出它的变化率。这样就能分清，哪些变化能靠重新选择底空间密度消除，哪些确实由方向本身造成。

## 18.1 在每个非零速度方向比较两种密度

设 $F$ 是 $n$ 维光滑流形上的强凸 Finsler 度量，用 $x^i$ 记底坐标，用 $v^i$ 记切向量分量。沿用第四章的能量 $E(x,v)=F(x,v)^2/2$，记其竖直 Hessian 为
$$
g_{ij}(x,v)=\frac{\partial^2 E}{\partial v^i\partial v^j}(x,v),\qquad v\ne0 .
$$
给流形选一个光滑正密度 $\mu=\sigma(x)|dx^1\cdots dx^n|$，不假定有定向。

**定义 18.1（畸变和 $S$-曲率）。** 令 $\gamma$ 是初始位置与速度为 $(x,v)$ 的能量参数测地线，定义
$$
\tau_\mu(x,v)=\log\frac{\sqrt{\det g_{ij}(x,v)}}{\sigma(x)},\qquad
S_\mu(x,v)=\left.\frac{d}{dt}\right|_{t=0}\tau_\mu(\gamma(t),\dot\gamma(t)).
$$
畸变 $\tau_\mu$ 比较的是同一底点处、由方向 $v$ 决定的内积密度与预选密度。坐标改变时，若切向量分量乘以 Jacobian 矩阵 $A$，则 $g$ 变为 $A^{-\mathsf T}g A^{-1}$，故分子和分母同乘 $|\det A|^{-1}$。因此 $\tau_\mu$ 是坐标无关的函数，$S_\mu$ 的定义也不依赖坐标。

由 $E$ 的正二次齐次性，$g$ 对速度为正零次齐次，故 $\tau_\mu(x,cv)=\tau_\mu(x,v)$ 对 $c>0$ 成立。初速度 $cv$ 的测地线是 $\gamma(ct)$，所以 $S_\mu(x,cv)=c S_\mu(x,v)$。不可逆度量下不能把 $c<0$ 填进这个公式：原度量的反向有向测地线不一定仍是它的测地线。

## 18.2 把相空间守恒变成局部公式

写能量测地喷流为
$$
\mathcal S=\sum_{i=1}^n\left(v^i\partial_{x^i}-2G^i(x,v)\partial_{v^i}\right),
$$
即沿测地线 $\dot x^i=v^i,\ \dot v^i=-2G^i$。

**命题 18.2（喷流迹公式）。** 在上述坐标中有
$$
S_\mu(x,v)=\sum_{i=1}^n\frac{\partial G^i}{\partial v^i}(x,v)
-\sum_{i=1}^n v^i\,\partial_{x^i}\log\sigma(x).
$$
上式的两个项分别依赖坐标，不能把第一个迹单独当成标量曲率。

**证明。** 用 Legendre 变换 $p_i=\partial_{v^i}E(x,v)$。它在删零处给出局部坐标，整体变换 $(x,v)\mapsto(x,p)$ 的 Jacobian 是块下三角矩阵，对角块为 $I$ 与 $g$，故拉回相空间密度 $|dx\,dp|$ 后得到 $\det(g)\,|dx\,dv|$。若 $H(x,p)=p(v)-E(x,v)$，其中 $v$ 由 Legendre 反变换得到，那么求导中的 $dv$ 项正好抵消，给 $\partial_{p_i}H=v^i$、$\partial_{x^i}H=-\partial_{x^i}E$。Euler–Lagrange 方程 $\dot p_i=\partial_{x^i}E$ 因而成为 Hamilton 方程。Hamilton 向量场对坐标密度的散度是
$$
\sum_i\bigl(\partial_{x^i}\partial_{p_i}H-\partial_{p_i}\partial_{x^i}H\bigr)=0.
$$
所以测地喷流保持拉回的相空间密度。对基础坐标密度 $|dx\,dv|$，喷流的散度是 $-2\sum_i\partial_{v^i}G^i$，原因是水平分量 $v^i$ 不依赖 $x^i$。换用 $\det(g)|dx\,dv|$ 时，散度多出 $\mathcal S[\log\det g]$，因此
$$
\mathcal S[\log\sqrt{\det g}]=\sum_i\partial_{v^i}G^i .
$$
从两边减去 $\mathcal S[\log\sigma]=\sum_i v^i\partial_{x^i}\log\sigma$，即得命题。

**例 18.3（两个零变化的机制）。** 若 $F$ 来自黎曼度量，取黎曼体积密度时分子与分母相同，故连 $\tau_\mu$ 都为零。若 $F$ 是平移不变的 Minkowski 范数而 $\mu$ 是常数倍 Lebesgue 密度，则 $\tau_\mu$ 可能随速度方向变化，但测地线的速度不变，故仍有 $S_\mu=0$。第二例不能用畸变恒为零来解释。

对第十四章的 Berwald 度量还能用平行移动统一处理。该章的线性平行移动保 $F$，故沿任意曲线的平行映射 $P:T_xM\to T_yM$ 把 $F_x$ 切球带到 $F_y$ 切球，对偶映射 $P^{-\mathsf T}$ 同样保余切球。用前后相配的标架量体积，第七章的 Busemann–Hausdorff 与 Holmes–Thompson 两种密度数值不变。对 $E_y(Pv)=E_x(v)$ 在速度处求二阶导，也知 $P$ 将 $g(x,v)$ 保到 $g(y,Pv)$。在能量测地线上速度正好由这个联络平行移动，故用任一自然密度的畸变均保持常数，$S$-曲率均为零。

## 18.3 换一份密度，能消掉什么

**命题 18.4（换密度的精确差）。** 若 $\widetilde\mu=e^\phi\mu$，则
$$
\tau_{\widetilde\mu}(x,v)=\tau_\mu(x,v)-\phi(x),\qquad
S_{\widetilde\mu}(x,v)=S_\mu(x,v)-d\phi_x(v).
$$
因此一个固定 $F$ 存在整流密度 $S_{\widetilde\mu}=0$，当且仅当对一份参考密度 $\mu$，函数 $S_\mu(x,v)$ 是某个恰当一形式 $\eta=d\phi$ 的方向取值 $\eta_x(v)$。若存在，整流密度在每个连通分支上只差正常数因子。

**证明。** 第一式直接代入对数，第二式沿测地线求导。对于存在性，若有整流密度，它与任一正密度的比值可写成 $e^\phi$，于是原来的 $S_\mu=d\phi$；反向用同一个 $\phi$ 代回即可。若两份密度都整流，则相对对数 $\phi$ 满足 $d\phi_x(v)=0$ 对所有非零速度成立，所以 $d\phi=0$，$\phi$ 在每个连通分支上常数。若对每个底点已知 $S_\mu$ 对速度线性，它确实拼成光滑一形式：局部逐个取非零坐标基向量求函数值就是其光滑系数。

特别地，$\tfrac12(S_\mu(x,v)+S_\mu(x,-v))$ 与密度选择无关，因为 $d\phi_x$ 是奇函数。对速度求两次导的张量也与密度无关。若 $n\ge2$，每个删零纤维连通；因此这一竖直 Hessian 为零就意味着在每个纤维上 $S_\mu$ 是仿射函数，再由正一次齐次性知它线性。还须另外检查得到的一形式是否恰当。一维删零纤维有两个分支，左右线性项可能不同，不能省去这项检查。

还有一个与密度无关的检验：若某条非零速测地线在时间 $T$ 后回到同一位置且同一速度，则
$$
\int_0^T S_\mu(\gamma(t),\dot\gamma(t))\,dt=0
$$
是由畸变的首尾差给出的。所以在整个删零切丛上严格为正的 $S_\mu$ 排除了这种周期测地线；仅仅回到同一个位置而速度不同，则没有上述等式的理由。

有关 Finsler 畸变与 $S$-曲率的几何背景，可参看 [Shen，Geometric Meanings of Curvatures in Finsler Geometry](https://arxiv.org/abs/math/0011136)。

## 18.4 习题

<div data-mb-exercise="ch18-ex01">

在实线用 $F(x,v)=|v|$ 和密度 $e^{cx}|dx|$，其中 $c$ 是常数。先在 $x$ 坐标中算 $S$-曲率，再用 $x=\sinh u$，在 $u$ 坐标中按喷流迹公式重算一次。

</div>

<div data-mb-exercise="ch18-ex02">

圆 $\mathbb R/2\pi\mathbb Z$ 带常系数单位黎曼度量。对光滑 $2\pi$ 周期函数 $a(x)$，何时可找到正密度使 $S_\mu(x,v)=a(x)v$？给出所有这类密度。

</div>

<div data-mb-exercise="ch18-ex03">

在欧氏空间取非零常协向量 $b$，$\|b\|<1$，令 $F(v)=|v|+b(v)$。对 Holmes–Thompson 密度，利用第七章的行列式公式说明畸变并不恒为零，而其 $S$-曲率恒为零。

</div>

<div data-mb-exercise="ch18-ex04">

在欧氏开集上令 $F(x,v)=e^{\psi(x)}|v|$。由 Euler–Lagrange 方程导出 $G$，计算相对 Lebesgue 密度的 $S$-曲率，并检查乘以 $e^{n\psi}$ 后确实将其消去。

</div>

<div data-mb-exercise="ch18-ex05">

在实线一段区间上取 $F(x,v)=|v|+b(x)v$，其中 $|b(x)|<1$。相对一般正密度 $\sigma(x)|dx|$，算两种速度符号下的 $S$。证明它的竖直 Hessian 恒为零，但在 $b'(x)\ne0$ 的点没有密度能使两个方向上的 $S$ 同时为零。

</div>

[本章习题解答](SOLUTIONS.md#第十八章)
