# 第四十八章　几万次成对比较，为什么仍只有几百份独立信息

有两百个试件，就可以做近四万次有序比较，但每个试件在很多对里反复出现。如果将这些对当成独立样本，置信区间就会过窄。上一章的秩损失还是分段线性的，不能拿经验 Hessian 当作通常的最小二乘 Hessian。本章先找总体损失在真值附近的曲率，再把经验得分拆成每个试件的一次贡献，从而分清斜率的不确定性和删失边界的影响。

## 48.1 总体曲率从残差跨过比较边界的速度来

沿用[第四十七章](47_gehan_rank_loss_for_censored_aft.md)的观测 $O_i=(X_i,Y_i,\Delta_i)$，设维数 $p$ 固定、$X_i$ 有界，且 $\operatorname{Var}(X_i)$ 正定（不含常数截距列）。再假设误差分布有严格正、有界、连续的密度 $f$，误差仍与协变量和删失边界独立。设两个独立试件的删失残差边界 $c_i,c_j$ 不会在有限值处正好相等，允许其中一个或两个为 $+\infty$。记
$$
Z=X_i-X_j,\quad W_j=\min(\epsilon_j,c_j),\quad \delta=\beta-\beta_0.
$$
在给定协变量、删失边界与 $W_j$ 后，有序得分的标量比较条件的概率恰为
$$
\Pr(\Delta_i=1,\ e_j(\beta)>e_i(\beta)\mid X_i,X_j,C_i,C_j,W_j)
=F\bigl(\min(c_i,W_j+Z^{\mathsf T}\delta)\bigr).
$$
这是把比较条件还原为 $\epsilon_i<W_j+Z^{\mathsf T}\delta$，再考虑发起比较者未删失。因为独立误差连续、有限删失边界无同值，$W_j=c_i$ 的概率为零，所以在 $\delta=0$ 处对这个阈值函数求导没有并列造成的歧义。

令总体对比为 $L(\delta)=\mathbb E[L_n(\beta_0+\delta)-L_n(\beta_0)]$。对比中每个经验项的差有有界斜率，不要求对数时间有有限矩。从上式微分总体得分得到
$$
A=\mathbb E[ZZ^{\mathsf T} f(W_j)\mathbf1\{W_j<c_i\}],\qquad
L(\delta)=\tfrac12\delta^{\mathsf T}A\delta+o(\|\delta\|^2).
$$
确切地说，$F$ 的有界密度和有界 $Z$ 给差商一个可积上界；因此可在期望内取导数，得到总体得分在零处的线性展开。真值处得分为零，对直线路径积分便得二次式。$A$ 正定：条件于协变量和删失边界，$\epsilon_j$ 落在 $c_i$ 以下有正概率，因而 $W_j<c_i$ 的条件概率也正，且 $f$ 处处严格正。对任意 $v\ne0$，$(v^{\mathsf T}Z)^2$ 在正概率集合上为正（其均值为 $2v^{\mathsf T}\operatorname{Var}(X)v$）。于是曲率不会在任何斜率方向消失。在没有删失时，$c_i=+\infty$、$W_j=\epsilon_j$，这个公式退化为 $\mathbb E[ZZ^{\mathsf T}]\int f(u)^2\,du$。

## 48.2 把得分拆回每个试件

真值处的有序得分可按无序对合并为对称核
$$
H(O_i,O_j)=\frac{Z}{2}\left[\Delta_i\mathbf1\{W_i<W_j\}
                         -\Delta_j\mathbf1\{W_j<W_i\}\right].
$$
由前章可知 $\mathbb EH=0$。定义单个试件的贡献 $\Psi(o)=2\,\mathbb E[H(o,O')]$，其中 $O'$ 是独立试件。减去两项单点贡献之后，剩余核 $D(o,o')=H(o,o')-(\Psi(o)+\Psi(o'))/2$ 对任一输入条件期望为零。因此
$$
G_n(\beta_0)=\frac1n\sum_i\Psi(O_i)+\binom n2^{-1}\sum_{i<j}D(O_i,O_j).
$$
两个不同的剩余核若用不相交的样本即独立，若只共享一个样本，则给定该样本后两个条件期望均为零，交叉矩也为零。因为核有界，后一平均的方差为 $O(n^{-2})$。普通中心极限定理给
$$
\sqrt n\,G_n(\beta_0)\ \Rightarrow\ \mathcal N(0,\Sigma),\qquad
\Sigma=\mathbb E[\Psi(O_i)\Psi(O_i)^{\mathsf T}].
$$
这就是配对不能当成独立样本的原因：除去单点部分后的残余才可以按配对数量控制，而主要波动是 $n$ 个单点贡献的平均。

## 48.3 让经验折线在局部球上逼近一个二次式

**定理 48.1（有限维秩估计的夹心极限）。** 在以上条件下，经验损失以概率趋于一存在最小点，且任取一个最小点 $\widehat\beta$，
$$
\sqrt n(\widehat\beta-\beta_0)=-A^{-1}\sqrt n\,G_n(\beta_0)+o_{\mathbb P}(1)
\ \Rightarrow\ \mathcal N(0,A^{-1}\Sigma A^{-1}).
$$

**证明。** 对每个固定局部方向 $u$，令 $\delta=u/\sqrt n$。把正部函数与真值处的线性项相减，有
$$
0\le [w+a]_+-[w]_+-a\mathbf1\{w>0\}
\le |a|\,\mathbf1\{|w|\le|a|\},\qquad w=W_j-W_i,\ a=Z^{\mathsf T}\delta.
$$
只对 $\Delta_i=1$ 的有序对计入，此时 $W_i=\epsilon_i$。$|a|=O(n^{-1/2})$，而条件于协变量、删失边界及 $W_j$，又发生 $\Delta_i=1$ 且 $|W_j-\epsilon_i|\le |a|$ 的概率至多 $2\|f\|_\infty|a|$。因此一个有序对的余项平方期望为 $O(n^{-3/2})$。对余项的配对平均，只有共享样本的两对可能相关；按共享至多 $O(n^3)$ 项并用 Cauchy–Schwarz，其方差为 $O(n^{-5/2})$。乘以 $n$ 后，中心化的余项依概率趋零。总体余项乘以 $n$ 则趋于 $u^{\mathsf T}Au/2$。于是
$$
Q_n(u):=n\bigl[L_n(\beta_0+u/\sqrt n)-L_n(\beta_0)\bigr]
=u^{\mathsf T}\sqrt n\,G_n(\beta_0)+\tfrac12u^{\mathsf T}Au+o_{\mathbb P}(1)
$$
对每个固定 $u$ 成立。

这一展开能在任意固定紧球上一致化：扣掉线性项后，左侧仍是凸函数，且逐点趋于连续的二次函数。在紧球外稍扩一个立方体，用有限细网格的顶点值作凸插值得到上界；下界可把靠近任意点 $u$ 的网格点写成 $u$ 与稍远一点的凸组合，再用外侧的上界。网格点的估计误差在有限集合上同时趋零，二次函数的一致连续性控制网格间的差。先固定网格后令 $n$ 增大，再把网格细化，就得紧集一致展开。

由得分的中心极限定理，其线性系数有界于概率意义；$A$ 正定，故可以取一个足够大的固定球，使球面上 $Q_n$ 以任意高概率严格高于 $Q_n(0)=0$。连续性使球内取得最小值；凸性排除了球外更低的点，因为连接球外点与零的线段必须穿过球面。再比较最小点与展开中二次函数的唯一最小点 $-A^{-1}\sqrt nG_n(\beta_0)$。两者的二次函数值之差，是以 $A/2$ 衡量的距离平方，不超过两倍的紧球一致展开误差；所以距离趋零。令球半径增大、失败概率趋零，得到所需。$\square$

## 48.4 如何估计夹心里的两块矩阵

在 $\widehat\beta$ 下重算配对核，以第 $i$ 个样本对其余样本的均值
$$
\widehat\Psi_i=\frac2{n-1}\sum_{j\ne i}H_{\widehat\beta}(O_i,O_j)
$$
取代 $\Psi(O_i)$，其中 $H_\beta$ 的大小关系按 $e_i(\beta),e_j(\beta)$ 判断。用这些向量的样本协方差估计 $\Sigma$。在真值处，给定 $O_i$ 后均值的条件方差为 $O(1/n)$，故这些贡献的均方平均估计误差趋零。用 $\widehat\beta$ 替换真值时，只有原来差小于一个与 $\|\widehat\beta-\beta_0\|$ 同阶的阈值的配对才可能改变得分；上节的密度界保证这类有权配对的比例依概率趋零。例如先取比 $n^{-1/2}$ 大得多而又趋零的确定阈值 $n^{-1/4}$，再用 Markov 不等式控制比例。核有界，故贡献向量的样本协方差一致收敛。

对 $A$，可以避开经验分段线性函数的点态二阶导数。取 $h_n=n^{-1/5}$，用
$$
\frac{L_n(\widehat\beta+h_n v)+L_n(\widehat\beta-h_n v)-2L_n(\widehat\beta)}{h_n^2}
$$
估计 $v^{\mathsf T}Av$。把中心换回 $\beta_0$ 的误差至多为常数倍 $\|\widehat\beta-\beta_0\|/h_n^2=o_{\mathbb P}(1)$，因为经验损失对参数有统一 Lipschitz 界。真值中心的差分是有界于 $O(h_n)$ 的配对核平均，乘以 $h_n^{-2}$ 后，抽样误差为 $O_{\mathbb P}(1/(\sqrt n h_n))=o_{\mathbb P}(1)$。总体差分趋于目标二次型。用坐标方向和两两方向和可恢复所有元素；最终报道斜率估计的渐近协方差时，将夹心矩阵估计再除以 $n$。

## 48.5 习题

<div data-mb-exercise="ch48-ex01">

**练习 48.1。** 无删失，标量协变量方差为 $\sigma_X^2>0$，误差为标准正态。用第 48.1 节的无删失公式求 $A$。

</div>

<div data-mb-exercise="ch48-ex02">

**练习 48.2。** 延续无删失设定，误差先只假定有连续分布函数且与协变量独立。证明 $\Psi(O_i)=(X_i-\mathbb EX)(1-2F(\epsilon_i))$，求 $\Sigma$。若再采用练习 48.1 的标准正态误差，给出 $\sqrt n(\widehat\beta-\beta_0)$ 的极限方差。

</div>

<div data-mb-exercise="ch48-ex03">

**练习 48.3。** 有人把第 48.4 节的差分步长改成 $h_n=n^{-1/3}$。中心误差的简单 Lipschitz 上界还会趋零吗？比较 $h_n=n^{-1/5}$，并解释不能仅凭这个上界判定前一选择实际不一致。

</div>

<div data-mb-exercise="ch48-ex04">

**练习 48.4。** 对标量的中心化对称核 $H$，证明 $\operatorname{Cov}(H(O_1,O_2),H(O_1,O_3))=\operatorname{Var}(\mathbb E[H(O_1,O_2)\mid O_1])$。这与按独立配对计算标准误相差在哪一个量级？

</div>

<div data-mb-exercise="ch48-ex05">

**练习 48.5。** 假定某条件比较中 $c_i=c_j=c_0$ 有限、$f(c_0)>0$。对 $G(s)=\mathbb E[F(\min(c_0,W_j+s))]$（$W_j=\min(\epsilon_j,c_0)$）求零点左右导数。这个计算说明原证明哪一步不能照搬？

</div>

[查看本章题解](SOLUTIONS.md#第四十八章)
