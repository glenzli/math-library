# 第二十六章　用添加与删除动态保持 Gibbs 点图

给定一张有局部排斥的点图分布，若每次都重新抽整张图，归一常数与大量相互作用常把计算变得很重。另一种办法是只提议加一个点、或让某个旧点离开。要使这种更新长期仍对应原来的 Gibbs 分布，不能只凭“加点时避开近邻”的直觉；要核对每条加点跃迁的平稳概率流，恰好可以由反向的删点跃迁补回。本章先在有限窗口里构造这部随机时钟，再用同一条恒等式证明可逆性和平均点数界。

## 26.1　从密度比得到加点速率

设 $\Lambda\subset\mathbb R^d$ 为有界 Borel 区域，$0<|\Lambda|<\infty$，采用有限简单点集 $\eta\subset\Lambda$。参考律 $\Pi$ 是强度为一的 Poisson 点图。令 $z>0$、$\phi:\mathbb R^d\to[0,\infty]$ 可测且满足 $\phi(x)=\phi(-x)$，定义
$$
w(\eta)=z^{|\eta|}\exp\!\left(-\sum_{\{x,y\}\subset\eta}\phi(x-y)\right),
\qquad
\pi(d\eta)=\frac{w(\eta)}{\mathbb E_\Pi w}\Pi(d\eta).
\tag{26.1}
$$
无穷相互作用对应零权重。分母至少为 $\mathbb P_\Pi(\eta=\varnothing)>0$，且至多 $\mathbb E_\Pi z^{|\eta|}<\infty$，故 $\pi$ 是概率律。定义
$$
\lambda(x,\eta)=z\exp\!\left(-\sum_{y\in\eta}\phi(x-y)\right),\qquad x\notin\eta.
$$
有 $w(\eta+x)=w(\eta)\lambda(x,\eta)$，其中 $\eta+x=\eta\cup\{x\}$。等式在旧图权重已经为零时照样成立，因为加点不能消除已经存在的禁止点对。Lebesgue 积分从不受有限多个已占位置影响，可在它们上任意补定义。

给每个点一个独立的单位速率指数寿命；提议在空间和时间上以强度 $z\,dx\,dt$ 到来，并配独立均匀标记 $u\in[0,1]$。当前位置 $x$ 若满足 $u\le\lambda(x,\eta)/z$ 就加入，再给它分配寿命；寿命结束时删除。任一有限时间段内只有有限个提议，而删点数不超过初始点数加接收的点数，故跳跃不会累积爆炸。记 $\eta-x=\eta\setminus\{x\}$，生成算子在有界测试函数上形式为
$$
LF(\eta)=\int_\Lambda\lambda(x,\eta)[F(\eta+x)-F(\eta)]\,dx
+\sum_{x\in\eta}[F(\eta-x)-F(\eta)].
\tag{26.2}
$$
这是连续位置上的纯跳过程；空间位置不需要先放到格点上。把全部提议都接收、并用同一组寿命的参考过程确实包含它的点，但两份分别有排斥的图之间没有自动的包含单调性。

## 26.2　加点与删点的流是同一条流

**定理 26.1（有限窗口 Gibbs 可逆性）。** 由 (26.2) 构造的过程以 $\pi$ 为平稳可逆律，且
$$
\mathbb E_\pi|\eta|=\mathbb E_\pi\int_\Lambda\lambda(x,\eta)\,dx\le z|\Lambda|.
\tag{26.3}
$$

**证明。** [第二十二章](22_finite_gibbs_papangelou_and_gnz_identity.md)的 GNZ 加删点公式用于 $G(x,\eta)=J(\eta,\eta+x)$，对任意非负函数 $J$ 给出
$$
\int\pi(d\eta)\int_\Lambda\lambda(x,\eta)J(\eta,\eta+x)\,dx
=\int\pi(d\zeta)\sum_{x\in\zeta}J(\zeta-x,\zeta).
\tag{26.4}
$$
左右分别是从旧图加点与从新图删点的同一条跨状态概率流。设 $Q(\eta,d\zeta)$ 是跳转速率核，不含原地未接收的提议。式 (26.4) 直接说明 $\pi(d\eta)Q(\eta,d\zeta)$ 在交换两图时不变。

为把这个流等式传到有限时间内的路径律，把路径按跳转次数和跳时积分。每条有 $k$ 次跳转的路径贡献 $\pi(d\eta_0)Q(\eta_0,d\eta_1)\cdots Q(\eta_{k-1},d\eta_k)$，再乘上各状态所历持留时长的指数因子：在 $\eta_j$ 停留 $s_j$ 的因子为 $\exp[-s_j Q(\eta_j,\text{全空间})]$。用流等式逐一反转转移核，并将持留段反序，积分表达式不变；有限时间内几乎处处只包含有限跳，所以这些路径项合起来仍不变。可逆性由此得到，末端边缘律也与开端一样。取 (26.4) 中的 $J=1$ 即得 (26.3)。

同一个加删点代换还给一条平方差公式。对有界实函数 $F$，由两向跳速的对称性把 $\mathbb E_\pi[F(-LF)]$ 平均成两向的平方差，再用 (26.4) 合并，得
$$
\mathbb E_\pi[F(-LF)]
=\mathbb E_\pi\int_\Lambda\lambda(x,\eta)[F(\eta+x)-F(\eta)]^2\,dx.
$$
这一等式衡量一次加删更新能改变多少函数值；它本身还没给出过程达到平衡要多久。要估那个时间，[下一章](27_common_proposal_disagreement_contraction.md)让两份初值不同的图共用提议。

## 习题

<div data-mb-exercise="ch26-ex01">

令 $\phi\equiv0$。给定初始有限点集 $\eta_0$，求时刻 $t$ 的点图分布，并从中核对 $\pi$。

</div>

<div data-mb-exercise="ch26-ex02">

设窗口内任意两个不同位置都不能共存，也就是相互作用恒为无穷。把允许状态限制在空图或单点图，求平稳占用概率，并说明占用时位置的分布。

</div>

<div data-mb-exercise="ch26-ex03">

若 $\Lambda=\Lambda_1\cup\Lambda_2$ 是两块不交窗口，跨窗相互作用恒为零。验证平稳律如何分解。从确定性的初始图开始，两个窗口的动态是否独立？

</div>

<div data-mb-exercise="ch26-ex04">

对边长一的一维窗口，若 $z=2$ 且最多允许一个点，求从空图初始时的占用概率 $p_t$。与忽略排斥时的平均点数比较。

</div>

<div data-mb-exercise="ch26-ex05">

在 $\phi=0$ 情形取 $F(\eta)=\mathbf1\{\eta=\varnothing\}$，用加点平方差公式直接算 $\mathbb E_\pi[F(-LF)]$，并从空态的生成算子再算一次。

</div>

## 延伸阅读

[Preston，《Spatial birth and death processes》](https://doi.org/10.1017/S0001867800040726) 讨论配置依赖的空间加删过程与平稳性。本章的窗口有限且相互作用非负，故有统一的加点提议强度和直接的有限跳路径证明。
