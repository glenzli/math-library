# 第四章　关键边与连通事件的正关联

把一张小方格网的开边概率从 $0.50$ 调到 $0.51$，左右贯通的机会会增加多少？列举所有开闭配置可以算，但网格稍大，配置数就随边数指数增长。我们换一个问题：只重拨一条边，什么时候会把“不通”变成“通”？这样的边多，贯通概率就对 $p$ 的变化更敏感。

还有一种常见的误算：两段通路都由独立边构成，就把两段事件的概率相乘。边独立，不等于事件独立；两段可能共用同一条边。本章从有限乘积概率出发，证明什么时候概率的乘积仍然有用，再把这种不等式传到无限方格上的连通事件。

## 4.1 一条边的开关与整张图的灵敏度

令 $E$ 为有限边集，配置 $\omega\in\{0,1\}^E$ 中 $1$ 表示开边。给定参数向量 $\mathbf p=(p_e)_{e\in E}$，写 $\mathbb P_{\mathbf p}$ 为各边相互独立、开边概率分别为 $p_e$ 的乘积测度。若各坐标同取 $p$，写 $\mathbb P_p$。说事件 $A$ **递增**，是指在保持其他边不变时打开任意闭边，已经发生的 $A$ 不会消失。第二章的横向开路事件就是一例；对偶闭路过矩形则不是递增事件。

固定某一边 $e$，令 $\omega^{e,i}$ 表示把 $\omega_e$ 改成 $i\in\{0,1\}$ 后的配置。对递增事件 $A$，定义
$$
\operatorname{Piv}_e(A)
=\{\omega:\omega^{e,1}\in A,\ \omega^{e,0}\notin A\}.
$$
称这样的 $e$ 对 $A$ **关键**。这里是比较两个配置，而不是说 $e$ 目前已经开着，也不是说它碰巧在某条开路上。$\operatorname{Piv}_e(A)$ 完全由其他边决定。

**定理 4.1（有限 Russo 公式）。** 设 $A$ 是有限边集 $E$ 上的递增事件，令 $F(\mathbf p)=\mathbb P_{\mathbf p}(A)$。则
$$
\frac{\partial F}{\partial p_e}(\mathbf p)
=\mathbb P_{\mathbf p}(\operatorname{Piv}_e(A)).
\tag{4.1}
$$
特别地，在共同参数 $p$ 下，
$$
\frac{d}{dp}\mathbb P_p(A)
=\sum_{e\in E}\mathbb P_p(\operatorname{Piv}_e(A))
=\mathbb E_p\!\left[\sum_{e\in E}\mathbf 1_{\operatorname{Piv}_e(A)}\right].
\tag{4.2}
$$
端点 $p=0,1$ 的导数理解为该概率多项式的导数，也等于相应的单侧导数。

**证明。** 把 $\omega_e$ 留到最后抽。对两种固定值，设
$$
a_i=\mathbb E_{\mathbf p}\!\left[\mathbf 1_A(\omega^{e,i})\right]\qquad(i=0,1).
$$
$a_i$ 与 $p_e$ 无关，所以 $F(\mathbf p)=p_ea_1+(1-p_e)a_0$ 对 $p_e$ 的偏导数就是 $a_1-a_0$。由于 $A$ 递增，两个指示数之差只取 $0,1$；取 $1$ 恰好是 $\operatorname{Piv}_e(A)$。这给出式 (4.1)，不需要对参数为 $0$ 或 $1$ 的零概率截面取条件期望。有限配置求和表明 $F$ 是多项式，沿对角线 $\mathbf p=(p,\ldots,p)$ 用链式法则得到式 (4.2)。

若 $A$ 既不是空事件也不是满事件，从全闭沿任意次序开到全开，至少有一步首次使 $A$ 发生。这一步给出某条边的一种关键配置。在 $0<p<1$ 时，其他边取这组配置的概率严格为正，故 $\mathbb P_p(A)$ 严格递增。这个论证只对固定有限事件给出严格性；边数不断增加时，式 (4.2) 没有提供可直接用于交换极限与微分的一致界。

## 4.2 两条不相交的路线，关键边有几条

**例题 4.2。** 在顶点 $(0,0)$ 到 $(2,0)$ 之间只保留两条路线：下方是沿 $y=0$ 的两条边，上方从 $(0,1)$ 经 $(1,1),(2,1)$ 绕下，共四条边。不存在别的边。求两端连通概率 $h(p)$ 和 $p=1/2$ 时的斜率。

**解。** 两条路线不共用边，至少一条完整开放的概率为
$$
h(p)=p^2+p^4-p^6.
$$
下方任一边关键，当且仅当该路线的另一条边开、上方路线没全开，概率为 $p(1-p^4)$。上方任一边关键，当且仅当另外三条上方边开、下方路线没全开，概率为 $p^3(1-p^2)$。因此
$$
h'(p)=2p(1-p^4)+4p^3(1-p^2)=2p+4p^3-6p^5.
$$
在 $p=1/2$，$h(p)=19/64$，$h'(p)=21/16$。如果两条路线都已经全开，六条边虽然各自都在一条开路上，但是一条都不关键；关掉任意一条，两端仍有另一条开路。

## 4.3 共享边：为什么乘积是下界

对配置采用逐坐标顺序。实函数 $f$ **递增**是指 $\omega\le\omega'$ 时 $f(\omega)\le f(\omega')$，不要求 $f$ 本身非负。记
$$
\operatorname{Cov}(f,g)=\mathbb E[fg]-\mathbb E[f]\mathbb E[g].
$$

**定理 4.3（Harris 正关联）。** 在有限积 $\{0,1\}^E$ 上，参数 $p_e$ 可以各不相同。若 $f,g$ 都递增，则 $\operatorname{Cov}_{\mathbf p}(f,g)\ge0$。特别地，对递增事件 $A,B$，
$$
\mathbb P_{\mathbf p}(A\cap B)\ge
\mathbb P_{\mathbf p}(A)\mathbb P_{\mathbf p}(B).
\tag{4.3}
$$

**证明。** 对边数归纳。没有边时函数为常数，协方差是零。否则固定一条 $e$，用 $f_i,g_i$ 表示在 $\omega_e=i$ 时的截面，用 $\mathbb E'$ 表示对其他边的平均。直接展开协方差得到
$$
\operatorname{Cov}_{\mathbf p}(f,g)
=(1-p_e)\operatorname{Cov}'(f_0,g_0)
+p_e\operatorname{Cov}'(f_1,g_1)
+p_e(1-p_e)(\mathbb E'f_1-\mathbb E'f_0)(\mathbb E'g_1-\mathbb E'g_0).
$$
两个截面都仍递增，前两项由归纳非负；两个平均差都非负，最后一项也非负。这一展开同样覆盖参数退化的情形。对指示函数取 $f=\mathbf 1_A,g=\mathbf 1_B$，就得到式 (4.3)。

例如，有限图上若 $A$ 是 $u$ 到 $v$ 有开路，$B$ 是 $v$ 到 $w$ 有开路，则 $A\cap B$ 里的两条路可以经 $v$ 接起来。由此
$$
\mathbb P_{\mathbf p}(u\leftrightarrow w)
\ge\mathbb P_{\mathbf p}(u\leftrightarrow v)\mathbb P_{\mathbf p}(v\leftrightarrow w),
$$
即使两段共享边也成立。相反，若 $A$ 递增、$B$ 递减，则 $B^c$ 递增，对 $A$ 与 $B^c$ 用式 (4.3) 并从 $\mathbb P_{\mathbf p}(A)$ 中减去，得到 $\mathbb P_{\mathbf p}(A\cap B)\le \mathbb P_{\mathbf p}(A)\mathbb P_{\mathbf p}(B)$。拼接估计先要核对事件的单调方向，还要核对两段确实相交，不能只看图上画得近。

## 4.4 从有限盒过渡到无限簇

对 $\mathbb Z^d$ 上的顶点 $v$，令 $\Lambda_n(v)=\{w:\|w-v\|_\infty\le n\}$，$\partial\Lambda_n(v)=\{w:\|w-v\|_\infty=n\}$。这里用 $B_n(v)$ 区别于第三章的自避路长度事件 $A_n(v)$。定义 $B_n(v)$ 为在盒内沿开边从 $v$ 到达盒边界的事件。通到大盒边界的路，沿着前段走必先到达小盒边界，所以 $B_{n+1}(v)\subseteq B_n(v)$。而 $v$ 的开簇 $C(v)$ 无限当且仅当每个 $B_n(v)$ 都发生：盒内点数有限，无限簇能走到任意距离；反之，盒边界上得到无限多个不同的可达顶点。

固定 $u,v$。两个 $B_n$ 只依赖两盒合并后的有限边集，故
$$
\mathbb P_p(B_n(u)\cap B_n(v))
\ge\mathbb P_p(B_n(u))\,\mathbb P_p(B_n(v)).
$$
令 $n\to\infty$，对两边用从上连续性和平移不变性，得到
$$
\mathbb P_p(|C(u)|=\infty,\ |C(v)|=\infty)\ge\theta(p)^2,
$$
其中 $\theta(p)=\mathbb P_p(|C(0)|=\infty)$。这给的是“两点各自处于某个无限簇”的概率下界，不证明两点属于同一簇，也不说明无限簇何时存在。这一章所用的乘积测度不等式和 Russo 公式也见 [Hugo Duminil-Copin, *Introduction to Bernoulli Percolation*, §§2.2、2.4](https://www.ihes.fr/~duminil/publi/2017percolation.pdf)。

## 习题

[查看本章题解](SOLUTIONS.md#第四章)

<div data-mb-exercise="ch04-ex01">

**练习 4.1**　三角形有直边 $e=\{u,w\}$ 与经 $v$ 的两条边 $f=\{u,v\},g=\{v,w\}$，三边独立以概率 $p$ 开。写出 $u,w$ 连通概率，算出三边各自关键的概率，并用它们复算导数。再解释闭着的边怎么也能关键。

</div>

<div data-mb-exercise="ch04-ex02">

**练习 4.2**　三条独立边的开边概率为 $a,b,c$。事件 $A$ 是至少两条边开。写出 $\mathbb P_{(a,b,c)}(A)$，算出关于 $a$ 的偏导，并直接描述第一条边关键的配置。在 $a=b=c=1/2$ 时，同步提高三个参数的斜率是多少？

</div>

<div data-mb-exercise="ch04-ex03">

**练习 4.3**　一棵树只有三条边 $\{s,v\},\{v,u\},\{v,w\}$，每条边独立以概率 $p$ 开。令 $A=\{s\leftrightarrow u\},B=\{s\leftrightarrow w\}$。算 $\mathbb P_p(A\cap B)-\mathbb P_p(A)\mathbb P_p(B)$，并和 $\mathbb P_p(A\cap B^c)-\mathbb P_p(A)\mathbb P_p(B^c)$ 比较。

</div>

<div data-mb-exercise="ch04-ex04">

**练习 4.4**　证明任意有限多个递增事件 $A_1,\ldots,A_k$ 的交集概率不小于各概率的乘积。在无限格上，给定顶点 $v_0,\ldots,v_k$，用有限盒逼近证明
$$
\mathbb P_p(v_0\leftrightarrow v_k)
\ge\prod_{i=1}^k\mathbb P_p(v_{i-1}\leftrightarrow v_i),
$$
其中不要求第 $i$ 段通路留在某个指定盒内。

</div>

<div data-mb-exercise="ch04-ex05">

**练习 4.5**　$A$ 为 $m\ge1$ 条边上的递增事件，令 $N=\sum_e\omega_e$。证明 $0<p<1$ 时
$$
\frac{d}{dp}\mathbb P_p(A)=\frac{\operatorname{Cov}_p(\mathbf 1_A,N)}{p(1-p)}.
$$
再证明任意 $0\le p\le q\le1$ 时，$0\le \mathbb P_q(A)-\mathbb P_p(A)\le m(q-p)$，并给出一个说明统一常数 $m$ 不能再小的事件。

</div>
