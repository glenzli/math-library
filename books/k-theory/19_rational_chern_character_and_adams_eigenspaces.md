# 第十九章　把 K 类按次数分开：Chern 特征标与 Adams 特征空间

在 $\mathbf{CP}^2$ 的整数 K 环里，$\psi^2$ 将 $x$ 送到 $2x-x^2$：一次方向在运算后多出一份二次成分。若将 $x$ 稍作修正，能否找到真正随次数缩放的坐标？Chern 特征标把线丛送到普通上同调中的指数，正好能读出这个分层。不过它引入了有理分母，因此首先要证明两件不同的事：它是否在有限胞腔空间上读尽所有有理信息，以及它丢掉的整数信息究竟是什么。本章从二球面的 Bott 归一出发，证明一般有限 CW 空间的比较，再明确写出几组坐标。

## 19.1　线丛的指数和普通次数

设 $X$ 是有限 CW 空间，写 $H^{\mathrm{ev}}(X;\mathbb Q)=\bigoplus_{j\ge0}H^{2j}(X;\mathbb Q)$，乘法取杯积。普通上同调也可在第十八章的同一分裂空间上用：若 $T$ 是射影丛的重言子线，$1,c_1(T^\vee),\ldots,c_1(T^\vee)^{r-1}$ 限到纤维给普通上同调的基。重复该章的骨架对论证（用普通悬挂同构和长正合列），可得这些幂也是上同调在底空间上的模基。因而普通上同调的拉回也单射。我们使用通常的 Chern 类及 Whitney 直和公式。

**命题 19.1（Chern 特征标）。** 自然环同态 $\operatorname{ch}:K^0(X)\to H^{\mathrm{ev}}(X;\mathbb Q)$ 由线丛规则
$$
\operatorname{ch}([L])=\exp(c_1(L))
 =\sum_{j\ge0}\frac{c_1(L)^j}{j!}
$$
唯一确定。$\operatorname{ch}_j$ 表示它在普通上同调次数 $2j$ 的分量。

**证明。** 对实际丛 $E$，令 $\operatorname{ch}_0(E)$ 是秩函数；对 $j\ge1$，把形式根 $\alpha_i$ 的幂和 $\sum_i\alpha_i^j$ 化成初等对称式的整数多项式，再用相应 Chern 类代入并除以 $j!$。因空间维数有限，这只需有限项。对拉回后分裂的 $E$，结果就是 $\sum_i\exp(\alpha_i)$。在能同时分裂两个丛的空间上，直和把两份列表拼起来；张量积列出所有 $\alpha_i+\beta_s$，因为线丛的张量第一类相加。因此式子对直和可加、对张量相乘。两边的普通上同调拉回单射，等式读回原空间，遂经 Grothendieck 群延拓到虚类。由 Chern 类的自然性得到自然性；若另一个自然环同态满足同一线丛规则，则拉回分裂后已相同，单射给唯一性。$\square$

特别地，若 $\gamma$ 是 $\mathbf{CP}^1$ 上的重言线丛，取第十六章归一的 $\beta=1-[\gamma]$，并记 $u=c_1(\gamma^\vee)$。由于 $u^2=0$，有 $\operatorname{ch}(\beta)=1-e^{-u}=u$，恰是二维球面上的整数生成元。一般指数公式会出现分母；这个球面上的精确归一却没有分母。

## 19.2　为什么不仅是一个比较映射，而且是有理同构

**定理 19.2（有限 CW 空间的有理比较）。** 对 $j=0,1$，以奇次按悬挂定义的 Chern 特征标给自然群同构
$$
K^j(X)\otimes_{\mathbb Z}\mathbb Q
  \xrightarrow{\operatorname{ch}}
\bigoplus_{\substack{d\ge0\\ d\equiv j\pmod2}}H^d(X;\mathbb Q).
\tag{19.1}
$$
在 $j=0$ 这也是环同构。

**证明。** 先对带基点空间用约化群，绝对版本通过 $X_+$ 读出。奇次特征标由 $\widetilde K^1(Z)=\widetilde K^0(\Sigma Z)$ 上的偶次特征标，再用普通悬挂同构移回 $\bigoplus_{d\ {\rm odd}}\widetilde H^d(Z;\mathbb Q)$；对相对群则取商空间。需检查偶、奇次放在同一条长正合列中仍与连接映射交换。令 $u=\operatorname{ch}(\beta)$ 为上节的二球面生成元。对 $y\in\widetilde K^0(Z)$ 有
$$
\operatorname{ch}(\beta\boxtimes y)=u\boxtimes\operatorname{ch}(y)
\quad\text{在 }\widetilde H^{\mathrm{ev}}(S^2\wedge Z;\mathbb Q)\text{ 中}.
\tag{19.2}
$$
可将两边拉至 $S^2\times Z$ 后用环同态性和自然性验证：商映射后的普通上同调拉回是单射，其像是 Künneth 分解中的两因子都约化的部分。式 (19.2) 正好说 K 理论的二重悬挂同构对应普通上同调的二重悬挂（选择 $u$ 固定方向）。现在对余纤维列 $A\to X\to X/A\to\Sigma A\to\cdots$ 使用约化群：在未把次数折回 $0,1$ 之前，各箭头由空间映射诱导，只需自然性。将两重悬挂折回时用 (19.2)，便补齐两种奇偶间的连接映射。张量 $\mathbb Q$ 保持这条 K 群列正合。

单球面先算：$S^{2r}$ 的约化偶次 K 群由 $\beta$ 的 $r$ 次外积生成（$r=0$ 时取 $S^0$ 的约化单位）；由 (19.2) 它送到普通上同调的相应生成元，另一奇偶次为零。奇球面悬挂一次即归到偶球面。有限楔和也同理。现在对骨架归纳，骨架商是有限个同维球面的楔和，所以相对项已有同构；旧骨架上的映射是同构时，两条长正合列的五引理给新骨架上的同构。零骨架可由点直接计算，这结束归纳。偶次的乘法已在命题 19.1 证明。$\square$

所以有理化前 $\operatorname{ch}$ 的加法核恰是 K 群的挠子群：挠类进入有理向量空间必为零；若一个类有零像，(19.1) 使它有理化后已是零，故被某个非零整数杀掉。有理比较没有声称整系数上满射或可逆。可对读 [Hatcher，《Vector Bundles and K-Theory》§4.1，命题 4.3–4.5](https://pi.math.cornell.edu/~hatcher/VBKT/VB.pdf#page=114)。

## 19.3　Adams 运算在第 $2j$ 次只乘 $m^j$

**推论 19.3（有理特征空间）。** 对 $m\ge1$ 与 $x\in K^0(X)$，
$$
\operatorname{ch}_j(\psi^m(x))=m^j\operatorname{ch}_j(x).
$$
固定任一 $m\ge2$，(19.1) 将 $K^0(X)\otimes\mathbb Q$ 中的 $m^j$ 特征空间同构到 $H^{2j}(X;\mathbb Q)$。

**证明。** 对线丛有 $c_1(L^{\otimes m})=m c_1(L)$，与指数的次数分量比较即得式子。对虚类取分裂拉回，把它写成线丛类的和差；两边可加且自然，普通上同调的拉回单射，故原等式成立。有理比较是同构，且 $m\ge2$ 时各 $m^j$ 互异，于是每个特征空间对应唯一的普通次数。$\square$

**例题 19.4（对角坐标不一定是整数坐标）。** 按第十八章取 $\mathbf{CP}^2$ 的 $x=1-[\gamma]$，取 $u=c_1(\gamma^\vee)$，则
$$
\operatorname{ch}(x)=u-\tfrac12u^2,\qquad
\operatorname{ch}(x^2)=u^2.
$$
所以 $x+\tfrac12 x^2$、$x^2$ 分别对应 $u,u^2$，是 $\psi^m$ 的 $m,m^2$ 特征向量。亦可直接算：$\psi^m(x)+\frac12\psi^m(x^2)=mx+(\frac{m^2}2-\binom m2)x^2=m(x+\frac12x^2)$。原来的整数基并没有坏；只是切成纯次数要用半个 $x^2$。

## 习题

[查看本章题解](SOLUTIONS.md#第十九章)

<div data-mb-exercise="ch19-ex01">

**练习 19.1。** 用初等对称式求 $\operatorname{ch}_2(E)$ 和 $\operatorname{ch}_3(E)$。若 $E=L\oplus L^\vee$ 且 $a=c_1(L)$，再算 $\operatorname{ch}(E)$ 到普通次数六，指出消失了哪些项。

</div>

<div data-mb-exercise="ch19-ex02">

**练习 19.2。** 在 $\mathbf{CP}^3$ 上取 $x=1-[\gamma]$、$u=c_1(\gamma^\vee)$。分别计算 $\operatorname{ch}(x),\operatorname{ch}(x^2),\operatorname{ch}(x^3)$，然后求恰送到 $u$ 的有理 K 类，并用推论 19.3 求 $\psi^m$ 对它的作用。

</div>

<div data-mb-exercise="ch19-ex03">

**练习 19.3。** 在 $S^{2r}$（$r\ge1$）上证明复向量丛的最高可能非零 Chern 类 $c_r$ 是 $(r-1)!$ 的整数倍（以球面的整数生成元作单位）。再证每个这样的倍数都可由某个秩允许增大的向量丛实现。

</div>

<div data-mb-exercise="ch19-ex04">

**练习 19.4。** 在 $\widetilde K^0(\mathbf{CP}^2)$ 的整格内，求 $\psi^2$ 的两个整数特征子群。求它们生成的子群的指数，判断是否存在由特征向量组成的整数基。

</div>

<div data-mb-exercise="ch19-ex05">

**练习 19.5。** 令 $M$ 是由次数 $d\ge2$ 的映射 $S^2\to S^2$ 附着一个三胞腔得到的 Moore 空间。用余纤维列计算 $\widetilde K^0(M)$ 和 $\widetilde K^1(M)$，在两种奇偶次各写出有理特征标的结果。说明和带单位的 $K^0(M)$ 有什么区别。

</div>
