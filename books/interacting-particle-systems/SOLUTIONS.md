# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 解。** 在 $h_1$，只有边 $\{1,2\}$ 的交换会改变构型，空位随之移到顶点 $2$。在 $h_3$，只有边 $\{2,3\}$ 的交换会改变构型。在 $h_2$，两条边都能移动空位。按定义 1.2，
$$
Q_2=
\begin{pmatrix}
-r&r&0\\
r&-(r+s)&s\\
0&s&-s
\end{pmatrix}.
$$
$f$ 在三个状态上的值依次为 $1,0,1$。用 $Q_2$ 乘以这三个值组成的列向量，得到
$$
(L_2f)(h_1)=-r,\qquad
(L_2f)(h_2)=r+s,\qquad
(L_2f)(h_3)=-s.
$$
因为 $r,s>0$，状态图是路径 $h_1-h_2-h_3$，从任一端点都能经 $h_2$ 到达另一端点。由命题 1.6，均匀分布 $(1/3,1/3,1/3)$ 平稳；由命题 1.8，它是唯一平稳分布。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 解。** 按定义 1.1，构型对应于 $V$ 的 $k$ 元子集。由命题 1.6，这些子集等概率。当 $k\ge 1$ 时，要占据 $x$，其余 $k-1$ 个点须从另外 $n-1$ 个点中选，所以
$$
\mathbb P_{\pi_k}(\eta(x)=1)
=\frac{\binom{n-1}{k-1}}{\binom nk}=\frac{k}{n}.
$$
当 $k=0$ 时，该概率为零，仍等于 $k/n$。

若 $n\ge 2$ 且 $k\ge 2$，要让 $x,y$ 同时被占据，只须再选 $k-2$ 个点，因此
$$
\mathbb P_{\pi_k}(\eta(x)=1,\eta(y)=1)
=\frac{\binom{n-2}{k-2}}{\binom nk}
=\frac{k(k-1)}{n(n-1)}.
$$
当 $k=0,1$ 时，两点不可能同时被占据，右端也等于零。由于占据值只取 $0,1$，协方差为
$$
\operatorname{Cov}_{\pi_k}(\eta(x),\eta(y))
=\frac{k(k-1)}{n(n-1)}-\frac{k^2}{n^2}
=-\frac{k(n-k)}{n^2(n-1)}.
$$
若 $0<k<n$，协方差严格为负，所以两个变量不独立；若 $k=0$ 或 $k=n$，两个变量都是常量，因而独立。$n=1$ 时，一点占据率的公式仍成立，但没有不同顶点可作两点比较。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 解。** 用被占据顶点的集合表示构型。正速率边只能在 $\{1,2\}$ 或 $\{3,4\}$ 内部交换。构型 $\{1,2\}$ 与 $\{3,4\}$ 中，每条正速率边的两端占据值都相同，因此它们各自形成一个单点分支。其余四个构型在两侧各有一个粒子，沿以下交换构成一个连通分支：
$$
\{1,3\}\ \longleftrightarrow\ \{2,3\}\
\longleftrightarrow\ \{2,4\}\
\longleftrightarrow\ \{1,4\}\
\longleftrightarrow\ \{1,3\}.
$$
六种构型均已列出。由命题 1.8，所有平稳分布恰好是给 $\{1,2\}$ 概率 $\alpha$，给 $\{3,4\}$ 概率 $\beta$，给其余四个构型各 $\gamma/4$，其中 $\alpha,\beta,\gamma\ge 0$ 且 $\alpha+\beta+\gamma=1$。

在四状态分支中，每个顶点恰好被两个构型占据。因此顶点 $1,2$ 的占据率都是 $\alpha+\gamma/2$，顶点 $3,4$ 的占据率都是 $\beta+\gamma/2$。四点占据率相同当且仅当 $\alpha=\beta$，此时都等于 $1/2$。例如，取 $\alpha=\beta=1/2$、$\gamma=0$，便得到四点占据率相同却不在整个状态层上均匀的平稳分布。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 解。** 两种动作都只移动已有的粒子，所以粒子数仍为一。按粒子位于 $x,y$ 的顺序，生成元矩阵为
$$
Q=\begin{pmatrix}
-u&u\\
v&-v
\end{pmatrix}.
$$
这里不能假设矩阵对称，但引理 1.5 仍适用。将概率行向量 $(p,1-p)$ 乘以 $Q$，得到平稳条件
$$
pu=(1-p)v.
$$
若 $u+v>0$，唯一平稳分布是
$$
\left(\frac{v}{u+v},\frac{u}{u+v}\right).
$$
这也包括恰有一个速率为零的情形：全部平稳质量在无法离开的那个状态。若 $u=v=0$，则没有跳变，所有概率分布都平稳。代入 $p=1/2$ 可知，均匀分布平稳当且仅当 $u=v$，其中它是唯一平稳分布当且仅当 $u=v>0$。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 解。** 沿用例题 1.10 的状态顺序。三个状态的离开速率分别为
$$
\lambda_1=a+c,\qquad \lambda_2=a+b,\qquad \lambda_3=b+c.
$$
令 $C=a+b+c$。按定义 1.2 的时钟构造，从 $h_i$ 开始，每次响铃有 $\lambda_i/C$ 的概率产生真正跳变；对 $j\ne i$，抽到导致 $h_i\to h_j$ 的边的概率为 $q_2(h_i,h_j)/C$。到达 $h_i$ 用到的是截至该次响铃的抽签，之后的抽签仍按原规则独立进行：这可在固定到达发生于第几次响铃的条件下检查，再对响铃编号求和。因此，略过任意多次无效响铃后，记录链的一步转移概率为
$$
R_{ij}
=\sum_{\ell=0}^{\infty}
\left(1-\frac{\lambda_i}{C}\right)^\ell
\frac{q_2(h_i,h_j)}{C}
=\frac{q_2(h_i,h_j)}{\lambda_i},
\quad j\ne i,\qquad R_{ii}=0.
$$
因为 $\lambda_i>0$，等不到下一次真正跳变的概率为零。

令 $D=\operatorname{diag}(\lambda_1,\lambda_2,\lambda_3)$。由上述转移概率和 $Q_2$ 的对角元可知 $Q_2=D(R-I)$。离散时间的概率行向量 $\nu$ 平稳，等价于 $\nu R=\nu$，即 $\nu D^{-1}Q_2=0$。行向量 $\nu D^{-1}$ 非负且总和为正；把它归一化，由引理 1.5 得到连续时间链的平稳分布。例题 1.10 已证明该分布只能是均匀分布，所以 $\nu_i/\lambda_i$ 必须是同一个常数。反过来，取 $\nu_i$ 与 $\lambda_i$ 成正比，就使 $\nu D^{-1}$ 成为常数行向量，从而满足 $\nu R=\nu$。因此记录链的唯一平稳分布为
$$
\nu=\frac{(a+c,\ a+b,\ b+c)}{2(a+b+c)}.
$$
它与连续时间链的均匀分布相同，当且仅当三个离开速率相同，也就是 $a=b=c$。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 题解。** 写 $u_i(t)=\rho_t(i)$。由命题 2.5，每条边只对自己的两个端点作出贡献，所以
$$
\begin{aligned}
u_1'&=2(u_2-u_1),\\
u_2'&=2(u_1-u_2)+(u_3-u_2),\\
u_3'&=u_2-u_3,\\
u_4'&=0.
\end{aligned}
$$
代入初值 $(1,0,0,1/3)$，得到初始右导数向量 $(-2,2,0,0)$，且 $u_4(t)=1/3$。第三站虽有 $u_3'(0)=0$，但对它的方程再求一次导数，得到 $u_3''(0)=u_2'(0)-u_3'(0)=2$。命题 2.5 的矩阵指数解在零点有幂级数展开，因此
$$
u_3(t)=t^2+O(t^3).
$$
第一站先改变第二站的密度，第二站的变化再通过另一条边传给第三站，所以第三站的变化从二次项开始。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 题解。** 记中心站的密度为 $u$，叶站 $1$ 的密度为 $v$。按命题 2.5，任意叶站 $i$ 都满足 $\rho_t'(i)=u-\rho_t(i)$，这里的撇号表示对时间求导。因此叶站 $2,3$ 的密度差满足 $d'=-d$，初值为零，所以它们的密度相等，记为 $w$。每次更新只是交换，故粒子总数恒为 $2$，取期望得 $u+v+2w=2$。

中心站的方程为 $u'=v+2w-3u=2-4u$。结合 $u(0)=1$，得到 $u=\frac12+\frac12e^{-4t}$。两个叶站方程相减，得到 $(v-w)'=-(v-w)$，而 $v(0)-w(0)=1$。因此
$$
v-w=e^{-t},\qquad v+2w=2-u=\frac32-\frac12e^{-4t}.
$$
解这两个等式，四站密度为
$$
\begin{aligned}
\rho_t(0)&=\tfrac12+\tfrac12e^{-4t},\\
\rho_t(1)&=\tfrac12-\tfrac16e^{-4t}+\tfrac23e^{-t},\\
\rho_t(2)=\rho_t(3)&=\tfrac12-\tfrac16e^{-4t}-\tfrac13e^{-t}.
\end{aligned}
$$

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 题解。** 每站恰好在 $A$ 的四种配置中的两种被占据，所以 $\rho_0(x)=1/2$。常值站点函数的离散拉普拉斯为零，由命题 2.5 的唯一性，$\rho_t(x)=1/2$ 对所有 $t\ge 0$ 成立。

对配置函数 $f=\mathbf 1_A$ 使用命题 2.3。若当前配置在 $A$ 内，连接两个满站的边与连接两个空站的边交换后都不改变配置；其余两条边每交换一次，两个粒子便落到环上相对的两站，配置离开 $A$。因此按定义 2.1，$(Lf)(\eta)=-2$ 对每个 $\eta\in A$ 成立。初态在 $A$ 内，故
$$
\left.\frac{d}{dt}\mathbb P(\eta_t\in A)\right|_{t=0+}=-2.
$$
若初始分布平稳，集合 $A$ 的概率应始终等于初值 $1$，右导数应为零。因此初始分布不平稳。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 题解。** 记 $p_t(x,y)=\mathbb P(X_t=y\mid X_0=x)$。在单粒子实验里，从 $x$ 出发时，站点 $y$ 的期望占据正是 $p_t(x,y)$。因此以 $\delta_x$ 表示在 $x$ 取值 $1$、在其余站点取值 $0$ 的站点函数，命题 2.5 给出
$$
p_t(x,y)=(e^{t\Delta_c}\delta_x)(y)=(e^{t\Delta_c})_{yx}.
$$
按定义 2.4，$\Delta_c$ 的非对角矩阵元为 $c_{xy}=c_{yx}$，所以矩阵对称。它的每个幂仍对称，指数级数之和也对称。故 $p_t(x,y)=(e^{t\Delta_c})_{xy}$，再对原过程应用命题 2.5，得到
$$
\mathbb E_x[\rho_0(X_t)]
=\sum_{y\in V}p_t(x,y)\rho_0(y)
=(e^{t\Delta_c}\rho_0)(x)=\rho_t(x).
$$
粒子只沿正速率的边移动，不能离开 $x$ 所在的分量。上式因而是该分量内初始密度的加权平均，权重非负且和为 $1$，所求上下界随即成立。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 题解。** 记 $m=|C|$。按命题 2.5 对 $C$ 内各站的方程求和，每条内部边的两项抵消，也没有通往外部的正速率边。因此 $\bar\rho_C$ 在任意时刻都是 $C$ 内的平均密度。对 $E_C(t)$ 求导，并代入命题 2.5 的方程。对每条内部边 $\{x,y\}$，两端合起来的贡献是
$$
\begin{aligned}
&2c_{xy}(\rho_t(x)-\bar\rho_C)(\rho_t(y)-\rho_t(x))\\
&\quad+2c_{xy}(\rho_t(y)-\bar\rho_C)(\rho_t(x)-\rho_t(y))
=-2c_{xy}(\rho_t(x)-\rho_t(y))^2.
\end{aligned}
$$
对边求和即得所要求的恒等式。记右端除去因子 $-2$ 后的非负边和为 $D(t)$。

若 $m\ge 2$，记 $C$ 内最小的正边速率为 $c_*>0$。对任意不同的 $x,y\in C$，取一条从 $x$ 到 $y$ 且不重复顶点的路径 $x=x_0,\ldots,x_\ell=y$，其中 $\ell\le m-1$。把密度差沿路径拆开，用柯西–施瓦茨不等式，得到
$$
(\rho_t(x)-\rho_t(y))^2
\le (m-1)\sum_{j=1}^{\ell}(\rho_t(x_{j-1})-\rho_t(x_j))^2
\le \frac{m-1}{c_*}D(t).
$$
这个上界在 $x=y$ 时也成立。由于 $\bar\rho_C$ 是当前平均值，展开平方可得
$$
E_C(t)=\frac{1}{2m}\sum_{x,y\in C}(\rho_t(x)-\rho_t(y))^2
\le \frac{m(m-1)}{2c_*}D(t).
$$
所以 $E_C'=-2D\le-\kappa E_C$，其中可取 $\kappa=4c_*/[m(m-1)]$。于是 $e^{\kappa t}E_C(t)$ 的导数非正，得到 $E_C(t)\le E_C(0)e^{-\kappa t}$。每一站的密度由此趋于 $\bar\rho_C$。若 $m=1$，该站没有正速率的邻边，密度等于初值，$E_C(t)$ 恒为零。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 解。** 按定义 3.1，每一步都用上一行的配置检查源点和终点。结果如下。

| 步 | 箭头 | 实际跳动的组 | 下组占据点 | 上组占据点 | 差集 |
| --- | --- | --- | --- | --- | --- |
| 0 | — | — | $\{p,s\}$ | $\{p,q,s\}$ | $\{q\}$ |
| 1 | $p\to r$ | 两组 | $\{r,s\}$ | $\{q,r,s\}$ | $\{q\}$ |
| 2 | $q\to p$ | 仅上组 | $\{r,s\}$ | $\{p,r,s\}$ | $\{p\}$ |
| 3 | $s\to q$ | 两组 | $\{q,r\}$ | $\{p,q,r\}$ | $\{p\}$ |
| 4 | $r\to q$ | 都不跳 | $\{q,r\}$ | $\{p,q,r\}$ | $\{p\}$ |
| 5 | $q\to p$ | 仅下组 | $\{p,r\}$ | $\{p,q,r\}$ | $\{q\}$ |

第一步和第三步，两份的源点都有粒子，终点都为空。第二步只有上组在 $q$ 有粒子，且它的 $p$ 为空。第四步两组的终点 $q$ 都已被占据。第五步两组的源点 $q$ 都有粒子，但只有下组的 $p$ 为空。差点在第二步由 $q$ 变成 $p$，在第五步由 $p$ 变回 $q$。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 解。** 先处理 $u\to v$ 时，粒子先到 $v$，于是下一根 $v\to w$ 也合法，结果是 $\{w\}$。若先处理 $v\to w$，源点 $v$ 为空，这次尝试按定义 3.1 被抑制；再处理 $u\to v$，结果是 $\{v\}$。两份图若各用一种顺序，便会从相同的初态得到这两个不同的单点集合，彼此都不包含。这不与命题 3.2 矛盾，因为两份图没有逐步收到相同的箭头。

若两根箭头 $e,f$ 的端点集合不相交，处理 $e$ 不会改动 $f$ 的任何一个端点，因而不会改变 $f$ 的合法性或它在自己端点上的更新结果。反过来也一样。处理完两根箭头之后，每个端点只受涉及自己的那根箭头影响，其余坐标保持原值。所以对每个配置 $\zeta$，都有 $U_e(U_f\zeta)=U_f(U_e\zeta)$。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 解。** 设原来的唯一差点为 $z$。命题 3.2 保证更新后仍有包含；定义 3.1 的更新保持两份各自的粒子数。所以更新后的差集仍有且只有一个点。

- 若 $z=x$，则下组的 $x$ 为空，上组的 $x$ 被占据，而两份在 $y$ 相同。差点从 $x$ 变到 $y$，当且仅当两份的 $y$ 都为空。此时只有上组跳，它把多出的占据点从 $x$ 移到 $y$；若 $y$ 已占，两份都不跳。
- 若 $z=y$，则下组的 $y$ 为空，上组的 $y$ 被占据，而两份在 $x$ 相同。差点从 $y$ 变到 $x$，当且仅当两份的 $x$ 都被占据。此时只有下组跳，它填上了自己在 $y$ 的空位，却在 $x$ 留下一个空位；若 $x$ 为空，两份都不跳。
- 若 $z$ 不是箭头端点，两份在端点上的状态相同，处理结果也相同，所以差点留在 $z$。

例如，在只有边 $x\to y$、另有孤立点 $w$ 的图上，取两对占据点集合
$$
(\{x\},\{x,y\}),\qquad (\{w\},\{w,y\}).
$$
两对的下组各有一粒，上组各有两粒，差集都是 $\{y\}$。第一对的下组可以跳，跳后差集是 $\{x\}$；第二对的两组在 $x$ 都为空，差集仍是 $\{y\}$。可见仅凭差集，甚至加上两份的粒子数，也不能决定这根箭头怎样更新差集。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 解。** 两份的第一声钟都触发合法跳跃，之后 $x$ 为空，再没有跳跃。记独立运行时两份的首响时间为 $T_\eta,T_\xi$。由泊松钟在长为 $t$ 的区间内零次计数的概率，
$$
\mathbb P(T_\eta>t)=\mathbb P(T_\xi>t)=e^{-ct}.
$$
这两个时间独立，分布连续，故同时首响的概率为零。

在时刻 $t$，若两份都还没跳或都已跳过，下组的粒子与上组的一个粒子在同一点，包含成立。恰有一份跳过时，下组的粒子所在点在上组为空。因此时刻 $t$ 不包含的概率是
$$
2(1-e^{-ct})e^{-ct}.
$$
只要第一声钟出现在 $[0,t]$ 内，先跳的一份就在那一刻造成失序，哪怕另一份后来跟上。因此区间内至少一次失序的概率为
$$
\mathbb P\bigl(\min(T_\eta,T_\xi)\le t\bigr)=1-e^{-2ct}.
$$
改用基本耦合后，两份在同一次首响时都跳，跳前跳后都包含。两个失序概率都为零，这也是定理 3.5 在本图上的结论。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 解。** 在定理 3.5 给出的同一个概率为一的事件上，对所有 $s\ge0$ 都有
$$
\sum_{v\in W}\eta_s(v)\le \sum_{v\in W}\xi_s(v).
$$
所以凡是下组达到阈值的时刻，上组也已满足阈值条件。下组满足条件的时刻集合包含于上组的相应集合，取下确界得到 $\tau_\xi\le\tau_\eta$。若下组一直达不到，取 $\tau_\eta=+\infty$，结论仍成立。于是对每个 $t\ge0$，
$$
\mathbb P(\tau_\eta\le t)\le \mathbb P(\tau_\xi\le t).
$$
每个到达时间只依赖对应的单份轨道。定理 3.5 保证基本耦合不改变单份过程的分布，所以换成独立运行，两边的概率都不变。

对于“恰好一个”，取四个点 $u,v,x,y$，仅设两条单位速率边 $u\to x$ 和 $v\to y$，令 $W=\{x,y\}$。下组初始为 $\{u\}$，上组初始为 $\{u,v\}$，两份在 $W$ 内都为空。记 $p=1-e^{-t}$。下组在时刻 $t$ 恰有一个占据点落在 $W$ 内，当且仅当 $u\to x$ 已经响过，概率是 $p$。上组的两条边互不干扰，钟也独立，恰有一个占据点落在 $W$ 内等价于恰有一只钟响过，概率是 $2p(1-p)$。取 $t=\log 4$，下组的概率为 $3/4$，上组的概率为 $3/8$，所问的比较方向反了。

</div>

## 第四章

[返回第四章正文](04_canonical_and_product_equilibria.md)

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1 题解。** 令 $\rho_k=k/n$，$a=\rho_k(1-\rho_k)/(n-1)$。固定总数时两个站都占据的概率比乘积分布下的 $\rho_k^2$ 少 $a$，由 (4.3) 即知。两种分布的一站边缘相同，所以把 $11$ 的质量减少 $a$ 后，要把 $10$、$01$ 各增加 $a$，最后 $00$ 的质量也相应减少 $a$。因此全变差距离为 $\tfrac12(4a)=2a$。当 $0<k<n$ 时，恰有一站占据的两个图样被抬高；$k=0$ 或 $n$ 时 $a=0$，两种窗口分布相同。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2 题解。** 对 $x\in A,y\in B$ 的有序站对求和。共有 $|A\cap B|$ 对是同一站，其协方差就是伯努利方差；其余 $|A||B|-|A\cap B|$ 对按 (4.3) 给负项。因此
$$
\operatorname{Cov}_{\pi_k}(N_A,N_B)=
\frac{n}{n-1}\rho_k(1-\rho_k)
\left(|A\cap B|-\frac{|A||B|}{n}\right).
$$
若 $A,B$ 是互补的非空窗口，$N_B=k-N_A$。按 (4.4)，$0<k<n$ 且 $0<|A|<n$ 保证 $N_A$ 方差为正。于是两个计数的方差相同、协方差为其负值，相关系数恰为 $-1$。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3 题解。** 记 $\rho_k=k/n$。从 (4.6) 得固定数窗口与 $\nu_{\rho_k}$ 的距离至多为
$$
\sqrt{\frac{m(m-1)}{4(n-1)(n-m+1)}}=O(m/n)=O(n^{-1/3}),
$$
因为 $n-m+1$ 与 $n$ 同阶。用共同均匀数逐站耦合，$\nu_{\rho_k}$ 与 $\nu_\rho$ 的窗口距离不超过 $m|\rho_k-\rho|\le m/n$。三角不等式给出结论。另一方面，由 $1-x\le e^{-x}$，
$$
\frac{(n)_m}{n^m}=\prod_{j=0}^{m-1}(1-j/n)
\le\exp(-m(m-1)/(2n)).
$$
这里 $m(m-1)/n$ 趋于无穷，故不重复的概率趋于零，(4.5) 中的重复概率上界趋于一。这不否定局部收敛，只说明编号碰撞界在这个尺度上不够用。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4 题解。** 全空和全满都不会跳动，所以它们的等权混合 $\Pi$ 平稳。单站的 $1$ 概率是 $1/2$，但在 $\Pi$ 下两站总是同时为 $1$ 或者同时为 $0$，故不同站点的协方差为 $1/2-1/4=1/4$，而独立平衡的协方差为零。

在 $m$ 站窗口，$\Pi$ 只把质量放在全零和全一两个图样上，二者各为 $1/2$。它可以看成均匀的独立图样条件于“全零或全一”，而这个事件在独立分布下的质量为 $2\cdot2^{-m}$。对同一有限分布和它在某事件内的条件分布，全变差距离等于该事件补集的质量（可在事件内、外分别求差求和）。故这里的距离为 $1-2^{1-m}$，包括 $m=1$ 时的零。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5 题解。** 对 $k$ 点集合 $B$，其无条件质量为 $\prod_{x\in B}p_x\prod_{x\notin B}(1-p_x)$。先提出与 $B$ 无关的因子 $\prod_{x\in V}(1-p_x)$，可知给定总数后的相对权重为
$$
\prod_{x\in B}\frac{p_x}{1-p_x}.
$$
若所有 $p_x$ 相同，权重在这一层为常数。反过来，对任意两个不同点 $x,y$，可在其余 $n-2$ 点中选 $k-1$ 个点组成 $C$，因为 $0<k<n$。比较 $C\cup\{x\}$ 与 $C\cup\{y\}$ 的权重，若该层均匀，消掉共同因子即得 $p_x/(1-p_x)=p_y/(1-p_y)$，故 $p_x=p_y$。

若正速率子图连通，第一章给出各粒子数层唯一的平稳分布。乘积分布若平稳，由总数守恒，它在每个正质量层内的条件分布也平稳；这里概率都严格介于零一之间，尤其一粒层有正质量。所以一粒层要均匀，所有 $p_x$ 必须相等。所有概率相等时，命题 4.1 已给出平稳性。

</div>

## 第五章

[返回第五章正文](05_exclusion_duality_and_correlations.md)

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 题解。** 取 $\eta$ 只在 $x$ 有粒、观察集合为 $\{y\}$。设 $p_t(x,y)$ 是这个有向系统的单粒转移概率，则试图使用的 (5.1) 要求 $p_t(x,y)=p_t(y,x)$。对不同站点 $x,y$，在 $t=0$ 求右导数，分别得到 $c_{xy}$ 与 $c_{yx}$，故所有反向速率都必须相同。

例如只有 $a\to b$ 一条速率 $c>0$ 的边，令 $\eta$ 只占据 $a$，$A=\{b\}$。左边是从 $a$ 出发已经跳到 $b$ 的概率 $1-e^{-ct}$，右边的单粒在 $b$ 没有出边，只能留在那里，故永远读不到初态的 $a$，结果为零。若两个方向速率相同，边的两个箭头对任何状态只可能有一个方向合法；$(1,0)$ 与 $(0,1)$ 都以同一速率互换。于是生成元等同于无序边交换，满足定理 5.2 的假设。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2 题解。** 从 $A=\{1,3\}$ 启动两粒对偶，其空位从 $2$ 出发。交换空位与相邻粒子正好使空位沿路径以速率 $1$ 移动；其余交换不改变空位。设空位在 $2$ 的概率为 $h(t)$。因为三处概率和为一，中点的流入总量为 $1-h(t)$，流出为 $2h(t)$，所以 $h'=1-3h$、$h(0)=1$。因此 $h(t)=1/3+(2/3)e^{-3t}$。因两端对称，空位在任一端的概率为 $(1-e^{-3t})/3$。由 (5.2)，当空位在 $2,1,3$ 时分别读出 $r_1r_3,r_2r_3,r_1r_2$，故
$$
\mathbb E[\eta_t(1)\eta_t(3)]
=\left(\frac13+\frac23e^{-3t}\right)r_1r_3
+\frac{1-e^{-3t}}3(r_2r_3+r_1r_2).
$$

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3 题解。** 匹配密度为 $1/3$，(5.4) 的整体因子是 $(3/2)(1/3)(2/3)=1/3$。从 $a$ 出发的单粒永远不到 $w$，而在 $\{a,b\}$ 上仍有 $p_t(a,a)=(1+e^{-2ct})/2$，所以
$$
\operatorname{Cov}(\eta_t(a),\eta_0(a))=\frac1{18}+\frac{e^{-2ct}}6,\qquad
\operatorname{Cov}(\eta_t(a),\eta_0(w))=-\frac19.
$$
两个极限分别为 $1/18$ 与 $-1/9$。虽然全局恰有一粒，但“这一粒在孤立点还是在两点分支里”也沿轨迹守恒，而且在所取的平衡下仍然随机。如果初始在 $w$，则 $a$ 永远没有占据；如果在两点分支里，长时间后 $a$ 的占据概率趋于 $1/2$。这份分支级的信息并未被全局总数固定下来。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 题解。** 各站点的两个邻居是 $j\pm1$（按 $n$ 取模）。三角恒等式给出
$$
(Q\phi)(j)=c(\phi(j-1)+\phi(j+1)-2\phi(j))=-\lambda\phi(j),
\qquad
\lambda=2c(1-\cos(2\pi/n))>0 .
$$
等比和给 $\sum_j\phi(j)=0$；用 $\cos^2\theta=(1+\cos 2\theta)/2$ 再用等比和，得到 $\sum_j\phi(j)^2=n/2$，这里 $n\ge3$ 保证第二个谐波不是常数。两种平衡的 $\mathbb E Y_t$ 都是零。将 (5.3) 和 (5.4) 各自乘 $\phi(x)\phi(y)$ 再求和，因为 $P_t\phi=e^{-\lambda t}\phi$，有
$$
\begin{aligned}
\mathbb E_{\nu_\rho}[Y_tY_0]&=\rho(1-\rho)\frac n2 e^{-\lambda t},\\
\mathbb E_{\pi_k}[Y_tY_0]&=\rho_k(1-\rho_k)\frac{n}{n-1}\frac n2 e^{-\lambda t}.
\end{aligned}
$$
固定总数公式的常数项因 $\sum_j\phi(j)=0$ 而消失。两式的时间积分各是其前置常数除以 $\lambda$。例如 $\rho=0$、$1$ 或 $k=0$、$n$ 时，相应的积分为零。

</div>

<div data-mb-solution="ch05-ex05-answer" data-mb-for="ch05-ex05">

**练习 5.5 题解。** 两站都被占据等价于总数为 $2$，该事件由守恒不改变，所以 $\mathbb E[\eta_t(a)\eta_t(b)]=pq$。用单粒转移概率，记 $\bar p=(p+q)/2$，有
$$
u_t(a)=\bar p+\tfrac{p-q}{2}e^{-2ct},\qquad
u_t(b)=\bar p-\tfrac{p-q}{2}e^{-2ct}.
$$
由 $pq=(\bar p)^2-(p-q)^2/4$，协方差为
$$
C_t(\{a,b\})=-\frac{(p-q)^2}{4}(1-e^{-4ct}).
$$
用 (5.5) 复核：两点集合只有一种，故 $L_2=0$；独立初态使 $C_0=0$，而 $b_s=c(p-q)^2e^{-4cs}$。将 $-b_s$ 在 $[0,t]$ 上积分，得到同一结果。在 $c>0$ 的条件下，严格负的充要条件是 $p\ne q$ 且 $t>0$。

</div>

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**练习 6.1 题解。** 在式（6.2）中取 $A=\{1\}$，有 $\lambda_1=1$、$k/n=2/5$，所以 $L\eta(1)=2/5-\eta(1)$。取 $A=\{1,2\}$，有 $\lambda_2=2(5-2+1)/5=8/5$，较低次的系数为 $(2-2+1)/5=1/5$，因此
$$
L(\eta(1)\eta(2))=\frac{\eta(1)+\eta(2)}5-\frac85\eta(1)\eta(2).
$$
因为 $L$ 将常数映成零，$L(\eta(1)-2/5)=-(\eta(1)-2/5)$，其 $-L$ 特征值为一。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**练习 6.2 题解。** 任一个一次单项式至少漏掉 $(1,2)$ 或 $(3,4)$ 这一整对，常数则两对都漏掉。把漏掉的一对交换，均匀分布与被测一次单项式不变，$F=(\eta(1)-\eta(2))(\eta(3)-\eta(4))$ 却变号，所以内积为零。又 $F$ 是二次多项式，故 $F\in W_2$，其 $-L$ 特征值为 $2(n-1)/n$。也可把四个二次单项式展开，式（6.2）的四个低次贡献抵消。该值小于两个一阶特征值的和 $2$：二者用同一套交换，跨两对的交换可能同时影响两个因子，不能把乘积当作两条独立链的结果。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**练习 6.3 题解。** 状态数为 $\binom42=6$，常数层维数为一。考虑 $\sum_x a_x\eta(x)$；若它为常数，任选互异的 $x,y$，固定另外一个顶点 $z$，比较 $\{x,z\}$ 和 $\{y,z\}$ 可得 $a_x=a_y$。所以只有所有 $a_x$ 相同的方向产生常数。等价地，$\sum_x a_x\eta(x)=0$ 仅在所有 $a_x=0$ 时成立，因为公共系数乘二为零。这说明 $U_1$ 的维数为四，而去掉常数后 $W_1$ 维数为三。$U_2=\mathbb R^{\Omega_2}$，故 $W_2$ 维数为二。式（6.3）的不同特征值 $(0,1,3/2)$ 的重数依次为 $(1,3,2)$。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**练习 6.4 题解。** 设第一链占据 $x$ 而空着 $y$。把 $x$ 与其他空位交换，有 $6-3-1=2$ 种，速率共 $2/6$；把 $y$ 与其他占据点交换，有 $3-1=2$ 种，速率共 $2/6$。此外两条链各有一只只交换 $\{x,y\}$ 的钟，再添总速率 $2/6$。在未相遇时三类事件的总速率始终为一，其余事件继续保持邻近，故没相遇的概率为 $e^{-t}$。代入 $t=\log4$ 得 $1/4$。已经相遇就一直共同交换，所以这正是仍不相等的概率，不是单纯的一个上界。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**练习 6.5 题解。** 只剩一个粒子时，记其位置为 $x$，$Lf(x)=n^{-1}\sum_{y\ne x}(f(y)-f(x))=\overline f-f(x)$。常数部分不变，中心化部分随半群乘 $e^{-t}$，所以
$$
P_t(x,y)=\frac1n+e^{-t}\left(\mathbf1_{\{x=y\}}-\frac1n\right).
$$
对 $y=x$ 的正偏差和其余位置的负偏差分别求和，精确总变差是 $(1-1/n)e^{-t}$。谱界为 $\tfrac12\sqrt{n-1}e^{-t}$，耦合界为 $e^{-t}$。三个量的指数率都是一，但光从谱界的初始密度范数出发，其前置常数随 $n$ 增大；邻近耦合的前置常数始终为一。

</div>

## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**练习 7.1 题解。** 从 $(1,0)$ 出发，两只独立的复制钟无论哪一只先响，都立即达成共识。第一次响的时间是两独立率 $c$ 的指数时间之最小值，故共识时间服从 $\operatorname{Exp}(2c)$。两方向率相同，最终全一和全零的概率各是 $1/2$。反查的两条祖先线也在第一只钟响时合并，取式（7.3），从独立 Bernoulli($p$) 初态出发的协方差为 $p(1-p)(1-e^{-2ct})$。初态恰两色一样时共识早已发生，但对偶的祖先合并时间仍不是零。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**练习 7.2 题解。** 两端各以率一从中间抄颜色，中间以率 $1/2$ 从每个端点抄颜色。于是单祖先游走的平稳权重是 $(1/4,1/2,1/4)$：例如端点到中间的权重流为 $(1/4)\cdot1$，中间回端点的流为 $(1/2)\cdot(1/2)$。加权颜色和 $\sum_x\pi_x\eta(x)$ 的生成元为零，或直接把每条边的加权漂移逐对相消；它在共识时变成零或一。正率两向路径允许按生成树传播一个颜色，定理证明里的等待界仍成立。故最终全一概率等于初始加权颜色和 $1/2$，而不是 $1/3$，因为原始复制速率在两个方向并不对称。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**练习 7.3 题解。** 从一个一出发，式（7.4）给 $1+1/2+1/3=11/6$。从两个一出发，按 $j=1,2,3$ 的项依次为 $2/3,1,2/3$，故 $u(2)=7/3$。由颜色互换对称性 $u(3)=u(1)$，端点 $u(0)=u(4)=0$。差分核对：$2u(1)-u(2)-u(0)=4/3=4/[1(4-1)]$，而 $2u(2)-u(1)-u(3)=1=4/[2(4-2)]$；$k=3$ 的式子由对称性相同，所以两个答案确实解同一个第一步方程。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**练习 7.4 题解。** 剩 $j$ 条线时，任取正被占据的两个不同位置，从前者跳到后者就是一次合并。共有 $j(j-1)$ 个有序对，每个跳跃速率 $1/n$，所以合并总速率为 $j(j-1)/n$。只改变线位置而不合并的跳跃不改变该速率，于是等下一次合并的期望为 $n/[j(j-1)]$。遍历 $j=n,n-1,\ldots,2$，线性取期望，
$$
\mathbb E T_{\rm coal}=\sum_{j=2}^n\frac{n}{j(j-1)}
=n(1-1/n)=n-1 .
$$
追到同一位祖先一定解释了同色，但追到几位不同祖先也可能都具有相同初始颜色。共识只需要颜色相同，并不需要把所有祖先合成一条；甚至全同色初态在时刻零就已经共识。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**练习 7.5 题解。** 记 $p=k/n$。单条祖先在任一点的平均颜色为 $p$。两祖先尚未合并时，来自两个不同点，初始乘积均值为 $k(k-1)/[n(n-1)]$；已合并时为 $p$。完全图上未合并的概率是 $e^{-2t/n}$，所以减去边际乘积 $p^2$ 后，
$$
\operatorname{Cov}(\eta_t(x),\eta_t(y))
=p(1-p)\left[1-\frac n{n-1}e^{-2t/n}\right].
$$
括号严格递增，初值 $-1/(n-1)$，极限一；因为 $0<p<1$，协方差在 $t=\tfrac n2\log[n/(n-1)]$ 处恰为零，此前负、此后正。负的开始值来自固定总数的抽取约束，正的后期值来自祖先合并。

</div>

## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**练习 8.1 题解。** 两站权重分别为 $1/k!$ 与 $1/(2^\ell\ell!)$。对总数 $M$，二项式定理给出
$$
Z_{2,M}=\sum_{k=0}^M\frac{(1/2)^{M-k}}{k!(M-k)!}=\frac{(3/2)^M}{M!}.
$$
于是 $\eta_1$ 是参数 $3$ 与 $2/3$ 的二项变量，取 $0,1,2,3$ 的概率依次为 $1/27,6/27,12/27,8/27$。$\mathbb E g_1(\eta_1)=\mathbb E\eta_1=2$，而 $\mathbb E g_2(\eta_2)=2(3-2)=2$；两者也都等于 $Z_{2,2}/Z_{2,3}=2$。若共同边权为 $p_{12}>0$，边的两向平均流量都是 $2p_{12}$。

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**练习 8.2 题解。** 三个 $(2,0,0)$ 的排列与三个 $(1,1,0)$ 的排列各有同一权重一。$\eta_1=0,1,2$ 的配置分别有 $3,2,1$ 个，故对应概率为 $1/2,1/3,1/6$。只有非空站才以单位强度出发，平均强度是 $1-\mathbb P(\eta_1=0)=1/2$。少一粒时有三种配置，恰有 $Z_{3,1}/Z_{3,2}=3/6$。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**练习 8.3 题解。** 用 $n-1$ 根隔板分开 $M$ 粒粒子，有 $Z_{n,M}=\binom{M+n-1}{n-1}$ 个弱组成。在第一站抽去恰好 $k$ 粒，将 $\eta_1\ge k$ 的配置一一对应到总数 $M-k$ 的配置。因此 $0\le k\le M$ 时
$$
\mathbb P(\eta_1\ge k)=\frac{Z_{n,M-k}}{Z_{n,M}}
=\prod_{j=0}^{k-1}\frac{M-j}{M+n-1-j},
$$
对 $k>M$ 尾概率为零；$k=0$ 的空积为一。令 $z=\rho/(1+\rho)$。固定 $k$ 时每因子都趋于 $z$，尾概率趋于 $z^k$；相邻尾概率相减，得几何极限质量 $(1-z)z^k$。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**练习 8.4 题解。** 给定目标配置 $\eta$。若上一跳到达 $j=i+1$，则必须有 $\eta_j\ge1$，且跳前配置是 $\zeta=\eta+e_i-e_j$。权重递推 $w_i(k)g_i(k)=w_i(k-1)$ 给出
$$
\pi_{n,M}(\zeta)g_i(\eta_i+1)=\pi_{n,M}(\eta)g_j(\eta_j).
$$
将右端对所有非空到达站 $j$ 求和，流入总量等于 $\pi_{n,M}(\eta)\sum_j g_j(\eta_j)$，这恰是 $\eta$ 的流出总量，也是逐状态平稳性方程。取 $M=1$，某站中的粒子能跳到下一站，直接跳回的边不存在，所以详细平衡失败；若 $M=0$，静止链则平凡可逆。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**练习 8.5 题解。** 在收敛半径内，幂级数及其导数可逐项处理。对 $0<z<R_i$，$\rho_i(z)=zZ_i'(z)/Z_i(z)$，故
$$
z\rho_i'(z)=\frac{zZ_i'(z)+z^2Z_i''(z)}{Z_i(z)}
-\left(\frac{zZ_i'(z)}{Z_i(z)}\right)^2
=\mathbb E\eta_i^2-(\mathbb E\eta_i)^2.
$$
第一项把 $\eta_i$ 与 $\eta_i(\eta_i-1)$ 的期望相加。常出发率下 $Z_i(z)=1/(1-z)$，故 $\rho_i(z)=z/(1-z)$，计算得到 $z\rho_i'(z)=z/(1-z)^2$，与几何分布的方差一致。$z=0$ 时分布退化在零，等式由连续性延伸。

</div>

## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**练习 9.1 题解。** 由命题 9.1 证明中的积分和 (9.1)，$Z(1)=4/3$、$\mathbb E\eta=1/2$。对 $0<u<1$，$\sum_{k\ge0}k(k-1)u^k=2u^2/(1-u)^3$。将非负项与积分交换得
$$
\sum_{k\ge0}k(k-1)w(k)=4\int_0^1(1-u)^3\frac{2u^2}{(1-u)^3}\,du=\frac83.
$$
除以 $Z(1)$ 后得到二阶阶乘矩 $2$，于是 $\operatorname{Var}(\eta)=2+1/2-(1/2)^2=9/4$。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**练习 9.2 题解。** $g(\ell)=(\ell+1)/\ell$ 使权重乘积望远镜化，得到 $w(k)=1/(k+1)$。对 $0<z<1$，
$$
Z(z)=\frac1z\sum_{m=1}^\infty\frac{z^m}{m}
=\frac{-\log(1-z)}{z},
\qquad
\rho(z)=z\frac{d}{dz}\log Z(z)
=\frac{z}{(1-z)[-\log(1-z)]}-1.
$$
对数级数可由几何级数在 $[0,z]$ 上逐项积分得到。因 $t\log(1/t)\to0$ 当 $t\downarrow0$，故 $\rho(z)\to\infty$。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**练习 9.3 题解。** $\rho_c=(1/3)/(1-1/3)=1/2$；总密度 $2$ 高于这个值。由 (9.3)，$\eta_0/n\xrightarrow{\mathbb P}2-1/2=3/2$，而 $\max_{1\le i<n}\eta_i/n\xrightarrow{\mathbb P}0$。有限坐标的条件分布趋近原独立几何律，故指定正常站非空概率趋于 $\sum_{k\ge1}(1-q)q^k=q=1/3$。这是单站占用的概率，不是该站占总数的比例。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**练习 9.4 题解。** 慢站固定 $k$ 粒时，两个正常站分掉 $3-k$ 粒，共有 $4-k$ 种；每个相应配置的未归一化权重是 $2^k$。总计权重依次为 $4,6,8,8$，合计 $26$。除以 $26$ 即为四种概率，平均值为 $(6+2\cdot8+3\cdot8)/26=23/13$。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**练习 9.5 题解。** 写 $p_n(j)=\mathbb P(\eta_0=j)$。剩下 $M_n-j$ 粒在 $n-1$ 个单位权重正常站作弱组成，故 $p_n(j)$ 正比于 $q^{-j}\binom{M_n-j+n-2}{n-2}$。对 $n\ge3$ 和 $0\le j<M_n$，
$$
\frac{p_n(j+1)}{p_n(j)}
=\frac{M_n-j}{q(M_n-j+n-2)}
\le\frac{M_n}{q(M_n+n-2)}
\longrightarrow \frac{\rho}{q(1+\rho)}<1.
$$
取这个极限与 $1$ 之间的 $r$，充分大 $n$ 时有 $p_n(j)\le r^jp_n(0)\le r^j$；若 $M_n=0$，结论显然也成立。求和给出 $\mathbb P(\eta_0\ge k)\le r^k/(1-r)$。取 $k=\lceil\epsilon n\rceil$，对任意 $\epsilon>0$ 上界趋于零，故 $\eta_0/n\to0$（依概率），亚临界时慢站没有留下数量级为 $n$ 的粒子。

</div>

## 第十章

<div data-mb-solution="ch10-ex01-answer" data-mb-for="ch10-ex01">

**解 10.1。** 静态边图样 $10$、$01$ 各有概率 $2\cdot4/(6\cdot5)=4/15$。净流只作差，等于 $(2-1)(4/15)=4/15$。每条边上的总流不抵消，等于 $(2+1)(4/15)=4/5$，沿六条边合为 $24/5$。前者统计一个方向多出的通过次数，后者统计无论方向的一切跳动。

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

**解 10.2。** $1010$ 的 $10$ 边有两条，出发速率为二；$1100$（包括跨首尾的边）只有一条 $10$，出发速率为一。它们仍各有平稳权 $1/\binom42=1/6$。不同状态的流出不用相等，每个状态只要自身的流入和流出相等；这里两个状态分别有两条、一条 $01$ 供流入，所以速率虽异，平稳权仍同。

</div>

<div data-mb-solution="ch10-ex03-answer" data-mb-for="ch10-ex03">

**解 10.3。** 粒子位于每站的概率 $1/n$；指定边若粒子在左端就有右流 $p$，在右端就有左流 $q$，故平均净流为 $(p-q)/n$。这等于 (10.1) 取 $k=1$。只向右时每次的等待均值为 $1/p$（此时 $p>0$），完成一圈要 $n$ 次跳，平均时间 $n/p$。

</div>

<div data-mb-solution="ch10-ex04-answer" data-mb-for="ch10-ex04">

**解 10.4。** Bernoulli 混合的流量是 $(p-q)\rho(1-\rho)=(p-q)(1/4-(\rho-1/2)^2)$，最大值在 $1/2$。固定粒子数时分母不变，$k(n-k)=n^2/4-(k-n/2)^2$；选离 $n/2$ 最近的整数。偶数 $n$ 时唯一为 $k=n/2$，奇数时两侧最近整数均可。

</div>

<div data-mb-solution="ch10-ex05-answer" data-mb-for="ch10-ex05">

**解 10.5。** 平稳链时间反向速率为 $\widehat r(\eta,\zeta)=\pi(\zeta)r(\zeta,\eta)/\pi(\eta)$，来自平稳两时刻联合概率互换。均匀 $\pi$ 使比值为一，故正是反着走原边：右跳速率从 $p$ 换成 $q$，左跳从 $q$ 换成 $p$。原流量取负，得到 $(q-p)k(n-k)/(n(n-1))$；若只有单向跳，反向过程恰为相反的单向跳。

</div>

## 第十一章

<div data-mb-solution="ch11-ex01-answer" data-mb-for="ch11-ex01">

**解 11.1。** $W(00)=\langle0|EE|0\rangle=1$、$W(01)=\langle0|ED|0\rangle=1$、$W(10)=\langle0|DE|0\rangle=2$、$W(11)=\langle0|DD|0\rangle=1$；所以概率是 $(1,1,2,1)/5$。状态 $10$ 由 $00$ 注入、或 $11$ 在右边取走后到达，每条单位速率，流入 $2/5$；它只能靠内部右跳去 $01$，出流也是 $2/5$。

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

**解 11.2。** $J_3=C_3/C_4=5/14$，所以左端占据均值 $1-5/14=9/14$，右端为 $5/14$。这里无需分别算状态概率，因为注入口、取走口和任一内边已经由同一个矩阵商统一。

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

**解 11.3。** $Z_0=1$；从 (11.2) 得 $Z_1=2$，$Z_2=2Z_1+Z_0^2=5$，$Z_3=2Z_2+2Z_0Z_1=14$。长度二的全水平路径有 $2^2=4$ 条，其余一条是先上再下，第一步不可先下。这与 $Z_2=5$ 相符。

</div>

<div data-mb-solution="ch11-ex04-answer" data-mb-for="ch11-ex04">

**解 11.4。** $J_n-1/4=3/[4(2n+1)]>0$，所以从上方趋近。它不能直接说明每站占据率趋于一半：比如左端均值 $1-J_n$ 反而趋向 $3/4$、右端趋于 $1/4$。内点方面，流量等式只约束 $\mathbb P(\eta_i=1,\eta_{i+1}=0)$，不独立决定各站边缘。

</div>

<div data-mb-solution="ch11-ex05-answer" data-mb-for="ch11-ex05">

**解 11.5。** 变换定义为 $(T\eta)_i=1-\eta_{n+1-i}$。内边的 $10\to01$ 在反向换序后变成 $01\to10$，再交换数字又回到 $10\to01$，速率不变。左注入映到右取走、右取走映到左注入，两者速率也相等，故生成元与 $T$ 交换。平稳分布唯一，施加 $T$ 得到的平稳分布只能是自身。奇数长度时中央站映到自己且占据取补，所以其均值等于 $1$ 减自己，即 $1/2$。

</div>

## 第十二章

<div data-mb-solution="ch12-ex01-answer" data-mb-for="ch12-ex01">

**练习 12.1 题解。** 两状态权分别为 $W(0)=\alpha^{-1}=3/2$ 与 $W(1)=\beta^{-1}=5$，所以 $Z_1=13/2$，空与满的概率为 $3/13,10/13$。定理给流量 $J_1=Z_0/Z_1=2/13$。直接算，空态注入为 $(3/13)(2/3)=2/13$，满态移出为 $(10/13)(1/5)=2/13$，两方向平衡。

</div>

<div data-mb-solution="ch12-ex02-answer" data-mb-for="ch12-ex02">

**练习 12.2 题解。** $w(EEe_0)=4$、$w(EDe_0)=2$、$w(DEe_0)=w((D+E)e_0)=3$、$w(DDe_0)=1$，分别对应 $00,01,10,11$。故 $Z_2=10$、$Z_1=3$。入口流量 $(4+2)\alpha/10=3/10$，内边只有 $10$ 会跳，流量 $3/10$，出口流量 $(2+1)\beta/10=3/10$，与归一化常数之比相符。

</div>

<div data-mb-solution="ch12-ex03-answer" data-mb-for="ch12-ex03">

**练习 12.3 题解。** 生成函数写成 $\sum_{k\ge0}s_k x(z)^k$，其中 $s_0=1$，$x(z)=z+z^2+2z^3+O(z^4)$、$x^2=z^2+2z^3+O(z^4)$、$x^3=z^3+O(z^4)$。于是 $Z_2=s_1+s_2$，$Z_3=2s_1+2s_2+s_3$。两速率都为一时 $s_k=k+1$，得到 $Z_2=2+3=5,\ Z_3=4+6+4=14$；这是第十一章的 $C_3,C_4$。

</div>

<div data-mb-solution="ch12-ex04-answer" data-mb-for="ch12-ex04">

**练习 12.4 题解。** 两速率和为一，所以由命题 12.3 得每格独立，满格概率 $1/3$。四格中恰有两格满的概率为 $\binom42(1/3)^2(2/3)^2=8/27$，任何边的流量是 $2/9$。一格链的平稳满格率总是 $\alpha/(\alpha+\beta)$，不论速率之和是多少；一格的分布本来就是伯努利分布，而且没有内边可再提供方程 $J=p(1-p)$，因此不能反推总和。

</div>

<div data-mb-solution="ch12-ex05-answer" data-mb-for="ch12-ex05">

**练习 12.5 题解。** 展开乘积并用 $DE=D+E$，目标等式等价于 $u-uv=zy$、$v-uv=z$。从 $u=zy+uv,\ v=z+uv$ 逐阶求系数，因常数项为零，任一阶所需的乘积系数只来自低阶，故解唯一。逆乘积再用 $wE=\alpha^{-1}w$、$De_0=\beta^{-1}e_0$，得到
$$
\sum_{n\ge0}Z_n(y)z^n=\frac1{(1-v/\alpha)(1-u/\beta)}.
$$
到二阶有 $u=zy+z^2y+O(z^3)$、$v=z+z^2y+O(z^3)$。取 $\alpha=1/2,\beta=1$ 后，$z^2$ 系数从一次项贡献 $3y$、平方项贡献 $4+2y+y^2$，总和 $4+5y+y^2$。这正是配置权 $4,2,3,1$ 分别按零格、一格、一格、两格聚合。

</div>

## 第十三章

<div data-mb-solution="ch13-ex01-answer" data-mb-for="ch13-ex01">

**练习 13.1 题解。** 较小速率 $a=1/4$，另一速率 $b=1$，因此 $R=3/16$。式 (13.1) 的常数为
$$
\frac{(1/4)(1/2)}{(3/4)(3/16)}=\frac89,
$$
故 $Z_n\sim(8/9)(16/3)^n$、$J_n\to3/16$。由 (12.2)，左端满格率趋于 $1-(3/16)/(1/4)=1/4$，右端满格率趋于 $(3/16)/1=3/16$。此处用到的是端点的流量等式，不是整个系统的独立性。

</div>

<div data-mb-solution="ch13-ex02-answer" data-mb-for="ch13-ex02">

**练习 13.2 题解。** 双极点位于 $R=3/16$，其二阶因子的系数 $A=(1/4)^2(1/2)^2/(3/16)^2=4/9$，所以 $Z_n\sim(4/9)n(16/3)^n$。保留命题 13.1 证明中的一阶极部，存在常数 $C$ 和 $\theta=R/r_0<1$ 使 $R^n Z_n=A(n+1)+C+O(\theta^n)$。因而
$$
\frac{J_n}{R}
=\frac{An+C+O(\theta^{n-1})}{A(n+1)+C+O(\theta^n)}
=1-\frac1n+O(n^{-2}).
$$
只从 $Z_n\sim A nR^{-n}$ 不足以读出这个一阶系数；用到了余项比常数更小的双极部展开。

</div>

<div data-mb-solution="ch13-ex03-answer" data-mb-for="ch13-ex03">

**练习 13.3 题解。** 此时 $\Phi(u)=(1-u)^{-2}$，所以 $\Phi'(1/2)=2/(1-1/2)^3=16$，式 (13.4) 给常数 $4/\sqrt\pi$。直接用 $Z_n=C_{n+1}=\binom{2n+2}{n+1}/(n+2)$，Stirling 公式给
$$
Z_n\sim \frac{4^{n+1}}{\sqrt{\pi(n+1)}(n+2)}
\sim \frac4{\sqrt\pi}\,4^n n^{-3/2}.
$$
两种计算一致。

</div>

<div data-mb-solution="ch13-ex04-answer" data-mb-for="ch13-ex04">

**练习 13.4 题解。** 记 $s=\sqrt{1-4z}$，则 $x=(1-s)/2$。生成函数为 $2/[s(1+s)]$，用 $1-s^2=4z$ 有
$$
\frac{2}{s(1+s)}=\frac{(1-4z)^{-1/2}-1}{2z}.
$$
所以 $Z_n=\frac12\binom{2n+2}{n+1}$，而 $J_n=\binom{2n}{n}/\binom{2n+2}{n+1}=(n+1)/(4n+2)$（$n\ge1$）。Stirling 公式给 $Z_n\sim 2\cdot4^n/\sqrt{\pi n}$，即 (13.5) 在 $b=1$ 时的常数。

</div>

<div data-mb-solution="ch13-ex05-answer" data-mb-for="ch13-ex05">

**练习 13.5 题解。** 固定 $\beta>1/2$ 时，函数在 $\alpha<1/2$ 为 $\alpha(1-\alpha)$，在 $\alpha\ge1/2$ 为常数 $1/4$。在切换点两侧一阶导数均趋于零，而二阶导数左右各为 $-2,0$，故一阶光滑但不二阶可导。若固定 $\beta<1/2$，函数在 $\alpha<\beta$ 为 $\alpha(1-\alpha)$，其后恒为 $\beta(1-\beta)$。在切换点左导数为 $1-2\beta>0$，右导数为零，因而已经有一阶折角。前一种达到内部的流量上限，后一种把限制端从入口切换成出口。

</div>

## 第十四章

<div data-mb-solution="ch14-ex01-answer" data-mb-for="ch14-ex01">

**解答 14.1。** $\nabla_{\!N}\phi_j=0$、$\Delta_N\phi=0$，因此漂移和每次噪声跳都为零。$\pi_t^N(1)=\pi_0^N(1)$ 逐条轨道恒成立，极限是 $\int_{\mathbb T}u_0$。同一条轨道的后续时刻返回完全相同的比例，相当于重新抄写同一份读数，而不是新增独立测量；初始比例的随机误差从头到尾共用。

</div>

<div data-mb-solution="ch14-ex02-answer" data-mb-for="ch14-ex02">

**解答 14.2。** 由 $\sin^2 z=z^2-z^4/3+O(z^6)$，有
$$
\lambda_{N,k}=4\pi^2k^2-\frac{4\pi^4 k^4}{3N^2}+O_k(N^{-4}).
$$
对 $N>k$，$0<\pi k/N<\pi$ 且 $\sin z<z$，所以离散的非负衰减速率较小，$t>0$ 时因子 $e^{-\lambda_{N,k}t}$ 较大。令 $\delta=\lambda_k-\lambda_{N,k}\ge0$，积分公式给
$$
0\le e^{-\lambda_{N,k}t}-e^{-\lambda_kt}=\int_{\lambda_{N,k}}^{\lambda_k}t e^{-vt}\,dv\le T\delta.
$$
所以全时段偏差为 $O_{k,T}(N^{-2})$。

</div>

<div data-mb-solution="ch14-ex03-answer" data-mb-for="ch14-ex03">

**解答 14.3。** $\phi(x)\mathbf1_{\{0\le x<r\}}$ 在环上只可能在 $0,r$ 不连续，且有界，因而 Riemann 和收敛到 $\int_0^r\phi(x)\,dx$。极限初值为 $u_0=\mathbf1_{[0,r)}$。常数模式给均值 $r$；两支第一模式给
$$
\int u_t(x)\cos(2\pi x)\,dx=e^{-4\pi^2t}\frac{\sin(2\pi r)}{2\pi},\quad
\int u_t(x)\sin(2\pi x)\,dx=e^{-4\pi^2t}\frac{1-\cos(2\pi r)}{2\pi}.
$$
尽管初始数组确定，其后的局部占据仍随机；证明只在测试尺度上把误差压小。

</div>

<div data-mb-solution="ch14-ex04-answer" data-mb-for="ch14-ex04">

**解答 14.4。** 两种初态都不被交换改变。故任意 $t$ 时 $E\pi_t^N(\phi)=(2N)^{-1}\sum_j\phi(j/N)$，极限是恒定密度 $1/2$ 的读数。但用 $\phi=1$ 时，一次实验的读数始终是 $0$ 或 $1$，距 $1/2$ 恒为 $1/2$，不可能依概率收敛到平均密度的读数。问题出在初始全局随机性从未分散，只有期望收敛不能代替初始经验测度的假设。

</div>

<div data-mb-solution="ch14-ex05-answer" data-mb-for="ch14-ex05">

**解答 14.5。** 时变探针比命题 14.1 多出确定项 $\pi_s^N(\partial_s g_s)ds$，而 $\partial_s g_s=-\Delta_N g_s$，恰抵消交换漂移，所以只剩补偿钟积分。离散热平均 $e^{u\Delta_N}$ 是一个随机游走的转移算子，最大范数收缩，并与平移交换，故 $\max_j|\nabla_{\!N}g_s(j)|\le\max_j|\nabla_{\!N}\psi_j|$。该最大值不超过 $\|\psi'\|_\infty/N$。应用同样的钟平方等距，得到
$$
\mathbb E|\pi_T^N(\psi)-\pi_0^N(e^{T\Delta_N}\psi)|^2\le \frac{T\|\psi'\|_\infty^2}{N}.
$$
这里只估一个终点，因此无需 Doob 不等式中的因子 $4$。

</div>

## 第十五章

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

**解答 15.1。** $\phi,\psi$ 都是归一的频率 $k$ 模式，热平均各乘 $e^{-4\pi^2k^2|t-s|}$。同一模式两时刻协方差均为 $\chi e^{-4\pi^2k^2|t-s|}$；两个不同模式任意两时刻协方差为零，因为 $\int\phi\psi=0$。把任意有限组各自读数放入定理，整个极限联合 Gaussian，跨两组的协方差为零，所以两组独立。独立不是来自两个模式衰减有不同速度：这个例子恰好速度一样。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

**解答 15.2。** 两个读数的方差都是 $\chi$，协方差为 $\chi e^{-\lambda t}$。所以
$$
\operatorname{Var}(W_t)=\chi+\chi e^{-2\lambda t}-2\chi e^{-2\lambda t}
=\chi(1-e^{-2\lambda t}).
$$
$\operatorname{Cov}(W_t,G_0)=\chi e^{-\lambda t}-e^{-\lambda t}\chi=0$。它们由联合 Gaussian 线性变换而来，故独立。这给出新噪声的精确方差，并不说 $G_t$ 和原读数独立。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

**解答 15.3。** $U_j$ 是相邻两占据不同的指示函数，均值 $2\chi$，方差 $2\chi(1-2\chi)$。两条邻边都不同只有 $010$ 与 $101$，其概率为 $\rho(1-\rho)^2+\rho^2(1-\rho)=\chi$，因此协方差为 $\chi-4\chi^2=\chi(1-2\rho)^2$，在 $\rho=1/2$ 为零；更一般的 $\rho$ 下可为正。命题 15.1 用有限的依赖邻居数控制这部分，没有将它强行置零。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

**解答 15.4。** 对所有时刻，$Y_t^N(1)=(K-N\rho)/\sqrt N$，其中 $K=\sum_j\eta_0(j)$ 服从 $\operatorname{Binomial}(N,\rho)$。由独立和的中心极限定理，极限是一个 $\mathcal N(0,\chi)$ 随机量，各时刻共用它。第十五章公式也给任意时刻间协方差 $\chi$，两者完全相同。若总数固定且按相应密度中心化，则 $Y_t^N(1)$ 恒为零，无论 $k_N$ 怎么变化；这里没有对固定总数情形的其他探针作过程极限断言。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

**解答 15.5。** 用格点平均内积做循环求和得 $-\langle h,\Delta_N h\rangle_N=N\sum_j|h(j+1)-h(j)|^2$。因 $\partial_s h_s=-\Delta_N h_s$，
$$
\frac d{ds}\langle h_s,h_s\rangle_N
=2N\sum_j|h_s(j+1)-h_s(j)|^2.
$$
故 $b_N=2\chi\int_0^T N\sum_j|h_s(j+1)-h_s(j)|^2ds=\chi(\|\phi\|_N^2-\|S_T^N\phi\|_N^2)$。热平均的收敛和 Riemann 和给极限 $\chi(\|\phi\|_{L^2(\mathbb T)}^2-\|S_T\phi\|_{L^2(\mathbb T)}^2)$。对频率为 $\lambda$ 的归一单模式得到 $\chi(1-e^{-2\lambda T})$，与练习 15.2 核对。

</div>

## 第十六章

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

**习题 16.1 解。** 接触长度为 $r_L=2,\ r_R=1/2$，总长 $R=3+2+1/2=11/2$。因此密度步差 $\delta=-6/55$，四站均值为
$$
(m_1,m_2,m_3,m_4)=\frac1{55}(32,26,20,14).
$$
内部向右净流量为两站之差 $6/55$。左接触给 $(1/2)(4/5-32/55)=6/55$；右接触给 $2(14/55-1/5)=6/55$。两者同为正，表示从高密度左库到低密度右库的净传输。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

**习题 16.2 解。** 不分水库时，单个位置的上跳总速率为 $u=\gamma_L\alpha+\gamma_R\beta$，下跳为 $v=\gamma_L(1-\alpha)+\gamma_R(1-\beta)$。故稳态占据概率为
$$
p=\frac{u}{u+v}=\frac{\gamma_L\alpha+\gamma_R\beta}{\gamma_L+\gamma_R}.
$$
左入向右的量 $\gamma_L(\alpha-p)$ 和右出的量 $\gamma_R(p-\beta)$ 相等，都是 $\gamma_L\gamma_R(\alpha-\beta)/(\gamma_L+\gamma_R)$。若只看二态状态变化，$(1-p)u=pv$ 就是其唯一一对转移的详细平衡条件，确实成立。按水库分开看时，这个等式只保证两个通道的总净量为零，不能使每个通道的净量为零。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

**习题 16.3 解。** 单位置从内点 $i$ 的吸收概率须满足 $h_{i-1}-2h_i+h_{i+1}=0$。左端方程为 $h_2-h_1-\gamma_Lh_1=0$；右端为 $h_{N-1}-h_N+\gamma_R(1-h_N)=0$。写共同差 $d=h_{i+1}-h_i$，两端给 $h_1=r_Ld$ 和 $h_N=1-r_Rd$，所以 $Rd=1$。这直接得
$$
h_i=(r_L+i-1)/R,\qquad
h_i\longrightarrow\frac{a+x}{1+a+b},\qquad
NJ\longrightarrow\frac{\alpha-\beta}{1+a+b}.
$$
最后两式用 $R/N\to1+a+b$、$(i-1)/N\to x$。正的 $a$ 或 $b$ 会在尺度变大后保留接触造成的落差。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

**习题 16.4 解。** 每个对偶位置最终被某个水库吸收；两库同为 $\rho$ 时，不论吸收去向，权重都是 $\rho^{|A|}$。对任意互不相交 $A,B$，用展开式
$$
\mathbb E_\pi\!\left[\prod_{i\in A}\eta_i\prod_{j\in B}(1-\eta_j)\right]
=\sum_{D\subseteq B}(-1)^{|D|}\rho^{|A|+|D|}
=\rho^{|A|}(1-\rho)^{|B|}
$$
得到任意给定占据与空位模式的乘积概率。详细平衡也可逐类检查：内边交换保持粒子数，所以配置权重不变，两向速率相同；一处由空到满把配置权重乘 $\rho/(1-\rho)$，反向速率对正向则乘 $(1-\rho)/\rho$，两者抵消。任一水库均满足这一点。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

**习题 16.5 解。** 两位置都占据时内部交换不改变集合，最先的有效动作是两端各速率一的吸收，左右各以 $1/2$ 的概率先发生。若先被右库吸收，剩下的位置在左站一，其到右库的概率是 $1/3$；若先被左库吸收，右站二剩余位置最终去左库的概率也是 $1/3$。因此两左、两右各以 $1/6$ 的概率发生，左右各一的概率是 $2/3$。代入对偶给
$$
\mathbb E_\pi[\eta_1\eta_2]=\frac{\alpha^2}{6}+\frac{2\alpha\beta}{3}+\frac{\beta^2}{6}.
$$
例如 $\alpha=\beta=\rho$ 时正好回到 $\rho^2$，但两库不同时不能把每个位置的吸收方向分别独立取样。

</div>

## 第十七章

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

**习题 17.1 解。** 此时 $R=4,\ \delta=1/8$，站点均值为 $3/8,1/2,5/8$，故单点方差分别为 $15/64,1/4,15/64$。不同位置的分母是 $3$，用 $L_i=i,\ B_j=4-j$ 得
$$
C_{12}=-\frac1{96},\qquad C_{13}=-\frac1{192},\qquad C_{23}=-\frac1{96}.
$$
总数的方差是对角之和加两倍的不同位置协方差和，即
$$
\operatorname{Var}_\pi(\eta_1+\eta_2+\eta_3)
=\frac{23}{32}-\frac5{96}=\frac23 .
$$
只拿单点方差相加会多出 $5/96$。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

**习题 17.2 解。** 此时两位置状态只有 $(1,2)$，内部交换不能改变它。左、右两种杀死方式的速率加起来为 $\gamma_L+\gamma_R$，稳态方程是 $-(\gamma_L+\gamma_R)C_{12}=\delta^2$，故
$$
C_{12}=-\frac{\delta^2}{\gamma_L+\gamma_R}.
$$
一般式在 $N=2$ 时 $R-1=r_L+r_R,\ L_1=r_L,\ B_2=r_R$；$r_Lr_R/(r_L+r_R)=1/(\gamma_L+\gamma_R)$，确实一致。注意这里 $\delta=(\beta-\alpha)/(1+r_L+r_R)$ 仍是链中梯度，不是整个水库差。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

**习题 17.3 解。** 对常数一的测试，
$$
\int_0^1 G(x,y)\,dy=\frac{x(1-x)}2,\qquad
\int_0^1\!\!\int_0^1 G(x,y)\,dx\,dy=\frac1{12}.
$$
总数归一后的方差与把它减去均值后相同，因此极限为
$$
\frac{\alpha+\beta}{2}-\frac{\alpha^2+\alpha\beta+\beta^2}{3}
-\frac{(\beta-\alpha)^2}{12}.
$$
前两项是独立近似的极限，真实结果再减掉最后一项。对题给 $\alpha,\beta$，独立近似为 $11/48$，修正为 $1/48$，真实极限为 $5/24$。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

**习题 17.4 解。** 由 $-\bigl(\sin(\pi x)/\pi^2\bigr)''=\sin(\pi x)$ 且两端为零，Dirichlet 逆作用后得到 $w(x)=\sin(\pi x)/\pi^2$。故
$$
\int_0^1\varphi(x)w(x)\,dx=\frac1{\pi^2}\int_0^1\sin^2(\pi x)\,dx
=\frac1{2\pi^2}.
$$
在方差中的非局部修正是 $-(\beta-\alpha)^2/(2\pi^2)$。同密度时水库差为零，有限链的不同位置协方差本就为零，极限自然只剩局部方差。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

**习题 17.5 解。** 写 $R_*=1+a+b$。若 $i<j$ 且 $x_i\to x,x_j\to y$，有 $L_i/N\to a+x$、$B_j/N\to b+1-y$、$R/N,(R-1)/N\to R_*$，故
$$
NC_{ij}\longrightarrow
-\left(\frac{\beta-\alpha}{R_*}\right)^2G_{a,b}(x,y),\qquad
G_{a,b}(x,y)=\frac{(a+\min(x,y))(b+1-\max(x,y))}{R_*}.
$$
对 $i>j$ 对称；这里是不同位置的公式，即使它们的缩放坐标最终相同，也不能用来替代单点方差。固定 $0<y<1$，左段斜率 $(b+1-y)/R_*$、右段斜率 $-(a+y)/R_*$，跳变为 $-1$。左端函数值等于 $a$ 乘左段斜率，右端等于 $-b$ 乘右段斜率，恰好是题给的两个 Robin 条件。因此该式仍是 $-d^2/dx^2$ 的 Green 核，只是接触足够慢时，核的端点条件不再是 Dirichlet。

</div>

## 第十八章　线段排斥的高度保序与精确谱隙

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

依次相加占据数得到 $(H_1,H_2,H_3,H_4)=(0,1,1,2)$，另有 $H_0=0,H_5=2$。四个生成元值是向右占据减向左占据，依次为 $(1,-1,1,-1)$。逐边看，边一是 $01$ 只可使 $H_1$ 增加；边二是 $10$ 只可使 $H_2$ 减少；边三是 $01$ 只可使 $H_3$ 增加；边四是 $10$ 只可使 $H_4$ 减少。每次改变的速率是 $1$，给出同一结果。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

开始时 $01\preceq10$。若共享一个无条件换位的时钟，第一次响后两条链分别变成 $10$ 和 $01$，顺序逆转。若用两个方向的钟，向上钟响时只有 $01$ 变成 $10$，两链合在上态；向下钟响时只有 $10$ 变成 $01$，合在下态。同态以后共享更新不会分开。对任何边际，现处于 $01$ 时只有向上钟会使它变化，速率为 $1$；现处于 $10$ 时类似。故只改变两条链的联合运行方式，没有改其单独跳率。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

空位在格点一或三时只能移向格点二，居中时可以往两侧移动，所有方向速率为一。按空位位置 $1,2,3$ 排序，
$$
\mathcal L=\begin{pmatrix}-1&1&0\\1&-2&1\\0&1&-1\end{pmatrix}.
$$
向量 $(1,1,1)$、$(1,0,-1)$、$(1,-2,1)$ 分别对应特征值 $0,-1,-3$，三者线性独立。于是 $-\mathcal L$ 的谱隙为 $1=2(1-\cos(\pi/3))$，等于定理值。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

沿五条内部边，极端高度差为 $(1,2,2,2,1)$；权重为 $(1/2,\sqrt3/2,1,\sqrt3/2,1/2)$。所以 $D_0=3+2\sqrt3$，$a_{\min}=1/2$，$\lambda=2-\sqrt3$。由（18.4），失配概率至多
$$
\min\{1,(6+4\sqrt3)e^{-(2-\sqrt3)t}\}.
$$
若直接代入 $t=0$，取最小值是必要的，因为指数上界的前系数大于一。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

将 $\eta_i$ 变为 $\eta'_i=1-\eta_i$，新粒子数为 $N-k$。取补与交换任意相邻坐标可交换，因此生成元（18.1）在取补后仍给对应的排斥链。新高度是 $H'_j=j-H_j$，故原来偏序的方向被反转。又有
$$
H'_j-\frac{(N-k)j}{N}
=-\left(H_j-\frac{kj}{N}\right),
$$
正弦权重只依赖 $N$，所以两个粒子数扇区的 $F$ 在取补时精确变号。

</div>

## 第十九章　正弦模态的涨落与线段排斥混合时间

<div data-mb-solution="ch19-ex01-answer" data-mb-for="ch19-ex01">

令 $\zeta=e^{2\pi\mathrm i/N}$。$N\ge2$，所以 $\sum_{j=0}^{N-1}\zeta^j=0$。取实部再用 $\sin^2(j\pi/N)=(1-\cos(2j\pi/N))/2$ 求和，得到 $N/2$；$j=0$ 的正弦项是零，可以删去。

若 $N$ 为偶数，占据序列 $1010\cdots10$（或其互补）在每条内部边都有不同占据数，且有 $N/2$ 个粒子。因此（19.3）保留全部平方权重，取到 $N/2$。更一般地，取等要求每条内部边都活跃，因为每个 $a_j>0$，删除任何一项都会严格减小。

</div>

<div data-mb-solution="ch19-ex02-answer" data-mb-for="ch19-ex02">

$\rho=k/N$，单点占据方差为 $\rho(1-\rho)$。对 $i\ne j$，联合占据概率为 $k(k-1)/(N(N-1))$，减去 $\rho^2$ 后协方差为 $-\rho(1-\rho)/(N-1)$。由于 $\sum_i b_i=0$，有 $\sum_{i\ne j}b_i b_j=-\sum_i b_i^2$，故
$$
\operatorname{Var}_\nu F=
\rho(1-\rho)\frac{N}{N-1}\sum_i b_i^2.
$$
由 $\cos^2 u=(1+\cos 2u)/2$ 和 $\sum_{i=1}^N e^{\mathrm i(2i-1)\theta}=0$，得 $\sum_i\cos^2((i-\tfrac12)\theta)=N/2$，所以 $\sum_i b_i^2=N/(2\lambda)$。代入即为 $k(N-k)/(2\lambda(N-1))$。

</div>

<div data-mb-solution="ch19-ex03-answer" data-mb-for="ch19-ex03">

这时 $\theta=\pi/2$，只有一个权重 $a_1=1$，两态的 $F$ 分别为 $+1/2,-1/2$。从 $F>0$ 的状态出发，二状态方程给仍在这一状态的概率为 $(1+e^{-2t})/2$：差于 $1/2$ 的部分以速率 $2$ 衰减。于是
$$
\mathbb E F=\tfrac12e^{-2t},\qquad
\operatorname{Var}(F)=\tfrac14(1-e^{-4t}),
$$
因为 $F^2$ 恒为 $1/4$。在（19.2）中 $\lambda=2$，$B=1/4$，故非平衡方差界恰为等号。这也与两态上 $\Gamma_F$ 恒为一吻合。

</div>

<div data-mb-solution="ch19-ex04-answer" data-mb-for="ch19-ex04">

这是 $\sin(k\theta)=1$ 的情形，且 $N^2\lambda\to\pi^2$。因此 $N^{-2}f_0=1/(N^2\lambda)\to1/\pi^2$。由精确平稳方差式，
$$
N^{-3}\operatorname{Var}_\nu F=\frac{1}{8\lambda N(N-1)}
\longrightarrow \frac{1}{8\pi^2}.
$$
初态信号在指数衰减前是 $N^2$ 阶，典型平稳涨落的标准差是 $N^{3/2}$ 阶。对任意时间的方差上界 $B$ 也是 $N^3$ 阶，故从最左态出发的均值要缩小约 $\sqrt N$ 倍，才降到这个共同方差尺度；（19.5）正把此前的信号分离变成混合下界。只比较初始均值和平稳方差还不够，必须同时控制演化中的方差。

</div>

<div data-mb-solution="ch19-ex05-answer" data-mb-for="ch19-ex05">

因 $0<k\theta\le\pi/2$，有 $\sin(k\theta)\ge 2k/N$。结合 $B\le k/\lambda$ 和 $N\sqrt\lambda\le\pi$，得到
$$
\frac{f_0\sqrt{1-\epsilon}}{\sqrt{8B}}
\ge \frac{\sqrt{1-\epsilon}}{\sqrt2\,N\sqrt\lambda}\sqrt k
\ge \frac{\sqrt{1-\epsilon}}{\sqrt2\,\pi}\sqrt k .
$$
故可取 $c_\epsilon=\log(\sqrt2\,\pi/\sqrt{1-\epsilon})$。当 $\lambda t<\tfrac12\log k-c_\epsilon$ 时，代入（19.5）会得到 $d(t)>\epsilon$；于是
$$
t_{\mathrm{mix}}(\epsilon)\ge
\lambda^{-1}\max\{0,\tfrac12\log k-c_\epsilon\}.
$$
$k$ 固定时，右端最多是常数乘 $N^2$，若括号不正则只给平凡下界；不能由此推出 $N^2\log N$。

</div>

## 第二十章

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

**20.1 解。** 单标签从一个顶点出发，每次唯一边钟响铃就切换顶点。时刻 $t$ 在另一顶点的概率等于速率一 Poisson 钟响奇数次的概率。也可设该跨块概率为 $p(t)$，由两状态方程 $p'=1-2p,p(0)=0$ 得
$$
 p(t)=(1-e^{-2t})/2.
$$
固定一个粒子时 $N=2$、$\rho=1/2$、$\chi=1/4$，$C_B(t)=p(t)$，由 (20.3) 得
$$
 \operatorname{Var}J_B(t)=\frac{2\cdot2\cdot(1/4)}{2-1}p(t)=p(t).
$$
事实上在交换次数为奇数时，净流为正一或负一且等概率；为偶数时净流为零，这也直接核对了方差。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

**20.2 解。** $N=3,|A|=1,|B|=2,\rho=1/3$，所以 $\chi=2/9$。由 (20.5)，$C_B(\infty)=2/3$。固定总数平衡的方差极限为
$$
 \frac{2\cdot3\cdot(2/9)}{3-1}\cdot\frac23=\frac49.
$$
乘积平衡的相应极限为 $2\cdot(2/9)\cdot(2/3)=8/27$。二者之比为 $3/2=N/(N-1)$，反映固定粒子数对初始占据协方差的修正，而单标签跨块热核量并没有改变。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

**20.3 解。** 划分的两块之间只有一条单位速率的边，所以由 (20.5) 得 $C_B'(0)=1$。于是乘积平衡的净流方差原点右导数为 $2\chi$，固定数平衡右导数为 $2N\chi/(N-1)$。也可从短时间只有一次跨边交换的主要概率出发：它在初始两端异质时才改变净流，乘积平衡中这两个相反占据的概率之和恰为 $2\chi$；固定数平衡中该概率为 $2K(N-K)/(N(N-1))=2N\chi/(N-1)$。这与公式完全一致。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

**20.4 解。** 非空真的连续区间在环图上有两个边界切口，即两条跨块边，各速率为一。因此 $C_B'(0)=2$，乘积平衡的方差初始增长率为 $2\chi\cdot2=4\chi$。割净流是经过两个边界进入该区间的带符号交换数之和；如果只给其中一条边计算净流，它不再等于该区间的总占据增量，因为另一个切口也能增减区间粒子数。所以不能直接把割净流的方差公式当成任何一条边净流的方差公式。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

**20.5 解。** 完全图单位边速率给生成元
$$
 (Lh)(x)=\sum_y h(y)-Nh(x).
$$
所以在常数方向特征值零，在其计数正交补特征值 $-N$。指数半群为常数投影加 $e^{-Nt}$ 乘该正交补投影，故
$$
 p_t(x,y)=\frac1N+e^{-Nt}\left(\mathbf1_{\{x=y\}}-\frac1N\right).
$$
跨块时 $x\ne y$，求和得到 $C_B(t)=(|A||B|/N)(1-e^{-Nt})$。固定数平衡净流方差为
$$
 \frac{2N\chi}{N-1}C_B(t)=\frac{2\chi|A||B|}{N-1}(1-e^{-Nt}).
$$
其原点导数及长期极限均与 (20.5) 的一般结论一致。

</div>

## 第二十一章

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

**21.1 解。** 将游走位移写为 $X_t=N_+(t)-N_-(t)$，两个 Poisson 变量独立且各参数为 $t$，所以 $\mathbb E X_t=t-t=0$，方差为 $t+t=2t$。特征函数由独立乘积得
$$
 \mathbb E e^{\mathrm i\theta X_t}
 =e^{t(e^{\mathrm i\theta}-1)}e^{t(e^{-\mathrm i\theta}-1)}
 =e^{-2t(1-\cos\theta)}.
$$
两个时钟合并后，总跳数过程速率为二，因此相邻跳跃间等待时间为速率二的指数随机变量，平均值为一半，但取值并非固定为一半。两时钟的下一次事件方向各以一半概率出现。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

**21.2 解。** 条件于交换钟，两个最终跨边的标签集合已经确定且不相交，各有 $m$ 个初始独立 Bernoulli 变量。故净流条件律是两个独立 $\operatorname{Binomial}(m,\rho)$ 随机变量之差。其条件特征函数为
$$
 \begin{aligned}
 &(1-\rho+\rho e^{\mathrm i\theta})^m(1-\rho+\rho e^{-\mathrm i\theta})^m\\
 &=[1-2\rho(1-\rho)(1-\cos\theta)]^m.
 \end{aligned}
$$
因为相减的两变量同分布，条件均值为零，方差为两方差之和，即 $2m\rho(1-\rho)=2m\chi$。这与定理21.1 中条件方差的表达式相同。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

**21.3 解。** 当 $\rho=1/2$，$\chi=1/4$，式 (21.3) 给
$$
 \operatorname{Var}J(t)\sim\frac12\sqrt{t/\pi},
 \qquad
 \sqrt{\operatorname{Var}J(t)}\sim\frac1{\sqrt2}(t/\pi)^{1/4}.
$$
因此方差的幂指数为 $1/2$，标准差的幂指数为 $1/4$。净流均值仍为零，不应将标准差的增长解释为平均向某个方向输运粒子。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

**21.4 解。** 总跳数 $N_+(t)+N_-(t)$ 服从参数 $2t$ 的 Poisson 分布。恰有一步的概率为 $2te^{-2t}$，此时绝对位移为一；任意样本路径的绝对位移不会超过总跳数。于是
$$
 2te^{-2t}\le\mathbb E|X_t|\le2t.
$$
由 $e^{-2t}=1-2t+O(t^2)$，可得 $\mathbb E|X_t|=2t+O(t^2)$。乘 $\chi$ 并使用 (21.2) 得 $\operatorname{Var}J(t)=2\chi t+O(t^2)$。短时间大部分路径根本不跳或只跳一步；长时间存在许多左右跳跃互相抵消，绝对位移典型大小变为平方根时间。因此两种不同时间尺度下的渐近行为并不矛盾。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

**21.5 解。** 条件于交换钟，净流等于两个独立同分布二项变量之差，交换两个变量不改变联合分布，因此条件律关于零对称。无条件分布作为这些对称条件律的混合，仍关于零对称。又 $|J(t)|$ 不超过指定边在该时段内的 Poisson 响铃数（每次增量模最多为一），故所有固定正整数阶矩都存在。对奇数 $k$，对称性给 $\mathbb E[J(t)^k]=\mathbb E[(-J(t))^k]=-\mathbb E[J(t)^k]$，所以为零。

这并不足以证明归一化极限正态。例如等概率取 $-1,1$ 的变量具有均值零、方差一且所有奇数阶矩为零，却不是正态变量。即使已知归一化净流方差趋一，仍需证明分布收敛以及识别其极限；方差恒等式只确定二阶尺度。

</div>

## 第二十二章

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

**22.1 解。** 这里 $r=\min(2,2)=2$，由 (22.8) 得
$$
 (\lambda_0,\lambda_1,\lambda_2)=(0,1,3/2),\quad
 (d_0,d_1,d_2)=(1,4-1,6-4)=(1,3,2).
$$
总重数 $1+3+2=6=\binom42$，与四点中选两个粒子位置的配置空间维数一致。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

**22.2 解。** $S\mapsto E\setminus S$ 将四粒子的配置双射到单空位配置，交换粒子与空位变成空位向任一其他点跳跃，速率仍为 $1/5$。所以 $r=1$、$-L$ 特征值为零与一，对应重数一、四。若每条交换速率改为一，新生成元为旧生成元的五倍，故特征值变为零与五，重数保持一和四。这正说明谱隙的数值需要结合时间速率规范。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

**22.3 解。** 此时 $m-2k=6-4=2>0$。引理22.1 给
$$
 D_3U_2-U_1D_2=2I,qquad
 \|U_2f\|^2=\|D_2f\|^2+2\|f\|^2.
$$
若 $U_2f=0$，右侧非负且第二项只有在 $f=0$ 时才为零，故 $U_2$ 单射。对 $H_2=\ker D_2$，由 $D_2$ 是单射 $U_1$ 的伴随，秩为 $\dim V_1=6$，故 $\dim H_2=\binom62-\binom61=15-6=9$。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

**22.4 解。** 由 (22.6)，$k=3,j=1,m=8$ 时代入得到
$$
 D_3h_3=(3-1)(8-3-1+1)h_2=10h_2 .
$$
由定义 $h_3=U_2h_2$，所以 $U_2D_3h_3=10h_3$。再代入 (22.7)，
$$
 -Lh_3=\frac{3(8-3+1)-10}{8}h_3=h_3.
$$
这与 (22.8) 的 $j=1$ 指数 $1\cdot(8-1+1)/8=1$ 相同。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

**22.5 解。** 只有一个粒子时配置空间就是 $E$，$r=1$，所以谱为零（重数一）及一（重数 $m-1$）。对点 $i$ 的函数直接计算
$$
 Lf(i)=\frac1m\sum_{j\ne i}(f(j)-f(i))
      =\bar f-f(i),
 \quad \bar f=\frac1m\sum_jf(j).
$$
因此 $f$ 分解为常数 $\bar f$ 及衰减指数一的中心化部分，$P_tf=\bar f+e^{-t}(f-\bar f)$。由此 $\operatorname{Var}_\pi(P_tf)=e^{-2t}\operatorname{Var}_\pi(f)$，而 $-Lf=f-\bar f$ 给 $\mathcal E(f,f)=\langle f,f-\bar f\rangle_\pi=\operatorname{Var}_\pi(f)$，两条 (22.9) 均取等。

</div>

## 第二十三章

<div data-mb-solution="ch23-ex01-answer" data-mb-for="ch23-ex01">

**23.1 解。** 由上一章练习22.1，非零特征值为一和 $3/2$，重数分别为三和二，故 (23.1) 给
$$
 \chi^2(t)=3e^{-2t}+2e^{-3t}.
$$
在 $t=0$ 时等于 $3+2=5$。状态数为 $\binom42=6$，确定初态对均匀平衡的卡方距离正为 $6-1=5$，与公式吻合。

</div>

<div data-mb-solution="ch23-ex02-answer" data-mb-for="ch23-ex02">

**23.2 解。** 卡方距离中的衰减指数是原生成元相应正谱值的两倍，因为定义中密度误差取平方，谱迹关系使用 $P_{2t}$。在 $t=\log2$ 时，
$$
 \chi^2(t)=3e^{-2\log2}+2e^{-3\log2}
 =3/4+2/8=1 .
$$
因此 $d_{\rm TV}(\log2)\le\tfrac12\sqrt1=1/2$。这是由卡方距离给的上界，不必等于真实总变差距离。

</div>

<div data-mb-solution="ch23-ex03-answer" data-mb-for="ch23-ex03">

**23.3 解。** 在 (23.5) 中取 $\theta=1/2$、$c=\log8$，于是
$$
 \frac{e^{-2c}}{\theta^2(1-\theta)^2}
 =\frac{1/64}{1/16}=\frac14.
$$
所以 $\liminf_{m\to\infty}d_{\rm TV}(\tfrac12\log m-\log8)\ge3/4$。即对充分大的系统，前侧这段时间仍能与均匀平衡以较大的总变差区别开来；这是下界而不是精确窗口曲线。

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

**23.4 解。** 对固定起点 $i$，以每个状态 $j$ 的指示函数代入半群公式，得
$$
 P_t(i,j)=\frac1m+e^{-t}(\mathbf1_{\{j=i\}}-1/m).
$$
因此到均匀平衡的距离为
$$
 d_{\rm TV}(t)=\tfrac12 e^{-t}
       [(1-1/m)+(m-1)/m]
       =(1-1/m)e^{-t}.
$$
对固定 $\eta\in(0,1)$，达到阈值的时间为 $\max(0,\log((1-1/m)/\eta))$，随 $m\to\infty$ 只趋于常数 $\log(1/\eta)$。这里粒子比例趋零，不满足定理23.2 与23.4 中严格正密度的联合假设，故没有 $(1/2)\log m$ 的总变差混合窗。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

**23.5 解。** 将速率由 $1/m$ 改为 $2/m$，整个生成元由 $L$ 改为 $\widetilde L=2L$，转移半群 $\widetilde P_t=P_{2t}$。所以对应总变差距离 $\widetilde d(t)=d_{\rm TV}(2t)$，混合阈值时间恰为旧时间的一半。由正文的正密度结论，
$$
 \widetilde t_{\rm mix}^{(m)}(\eta)
 =\tfrac12 t_{\rm mix}^{(m)}(\eta)
 =\tfrac14\log m+O_{\theta,\eta}(1).
$$
同时 $-\widetilde L$ 的谱隙为二，而不是一。配置空间和粒子比例未变，但时间尺度加速，故引用特征值或混合时间时必须明确交换速率的规范。

</div>

## 第二十四章

<div data-mb-solution="ch24-ex01-answer" data-mb-for="ch24-ex01">

两祖先相遇的总跳率为 $2+1=3$，折扣率为 $2\eta=1$，所以 $h_\eta=3/(3+1)=3/4$。两点平稳协方差为 $(1/4)(3/4)(3/4)=9/64$。

</div>

<div data-mb-solution="ch24-ex02-answer" data-mb-for="ch24-ex02">

要求 $50e^{-t/5}\le0.01$，等价于 $t\ge 5\log5000$。例如取 $t=43$ 已足够。它是统一上界给出的时间，不必是实际最短混合时间。

</div>

<div data-mb-solution="ch24-ex03-answer" data-mb-for="ch24-ex03">

三站各先见重置的概率依次为 $1,10/12,10/15$。这些第一事件类型只依赖各接收站点的不同 Poisson 时钟，所以相互独立；全部先重置的概率为 $1\cdot(5/6)\cdot(2/3)=5/9$。在这个事件上直接读到三个独立重置颜色，可与乘积律一致，故两律总变差不超过 $4/9$。若只用并集界也可得 $0+2/12+5/15=1/2$ 的上界。

</div>

<div data-mb-solution="ch24-ex04-answer" data-mb-for="ch24-ex04">

站点置换对称，所以所有对角线外的 $h_\eta$ 均为同一常数 $h$。从一对不同站点出发，只有跳到对方所在站的两种跳转会把函数值由 $h$ 变为 1，速率各为一；其他跳转仍是不同站点，贡献零。于是（24.4）给 $4h=2(1-h)$，解为 $h=1/3$。

</div>

<div data-mb-solution="ch24-ex05-answer" data-mb-for="ch24-ex05">

颜色变量为 $0,1$，故异色指示为 $\xi(i)+\xi(j)-2\xi(i)\xi(j)$。取期望得到 $2p-2[p^2+p(1-p)h_\eta]=2p(1-p)(1-h_\eta)$。独立情形的异色概率是 $2p(1-p)$；由于 $h_\eta\ge0$，这里不会更大。若 $0<p<1$ 且有正概率合并，则严格更小。

</div>

## 第二十五章

<div data-mb-solution="ch25-ex01-answer" data-mb-for="ch25-ex01">

$\theta_N=1$，$\alpha_N=\beta_N=1/2$。由 Beta 混合，零个 1 的概率为
$$
 \frac{(1/2)(3/2)(5/2)}{1\cdot2\cdot3}=\frac{5}{16}.
$$
对称性给三个 1 的概率也为 $5/16$，剩下的概率 $6/16$ 由一个与两个 1 均分，各为 $3/16$。

</div>

<div data-mb-solution="ch25-ex02-answer" data-mb-for="ch25-ex02">

$\theta_N=2$、$\alpha_N=\beta_N=1$，所以 $\Theta_N$ 在 $[0,1]$ 均匀。混合后二项的第 $k$ 个概率是 $\binom Nk B(k+1,N-k+1)=1/(N+1)$，故 $K$ 在 $0,\ldots,N$ 上离散均匀。比例方差由（25.4）为 $(N+2)/(12N)$，比例依分布趋向 $[0,1]$ 上的连续均匀。

</div>

<div data-mb-solution="ch25-ex03-answer" data-mb-for="ch25-ex03">

固定速率给 $\gamma=\eta/\kappa=1/8$。由（25.6），极限方差为 $(1/4)(3/4)(1+8)=27/16$，是独立站点方差 $(1/4)(3/4)=3/16$ 的九倍。额外波动与共享比例有关，不是单站的 Bernoulli 方差变大。

</div>

<div data-mb-solution="ch25-ex04-answer" data-mb-for="ch25-ex04">

给定 $\Theta_N=t$，二项矩给 $\mathbb E[(K/N)(1-K/N)\mid t]=(1-1/N)t(1-t)$。因此其均值是
$$
 (1-1/N)\,p(1-p)\frac{\theta_N}{1+\theta_N}.
$$
事件 $d\le K/N\le1-d$ 上，左侧的被期望量至少 $d(1-d)$。用 Markov 不等式，上式除以 $d(1-d)$ 即给所求概率上界，随 $\theta_N\to0$ 趋零。

</div>

<div data-mb-solution="ch25-ex05-answer" data-mb-for="ch25-ex05">

固定 $N$ 时，$\kappa\downarrow0$ 仍使 $\theta_N\to\infty$，所以 Beta 混合参数的方差趋零、均值为 $p$，由 Chebyshev 界 $\Theta_N\to p$ 依概率。对每个 $k$，将有界连续函数 $\binom Nk t^k(1-t)^{N-k}$ 取期望，即得极限为 $\operatorname{Binomial}(N,p)$ 的第 $k$ 项。$\kappa=0$ 时动力学中只剩相互独立的重置时钟，各位置最终忘掉初态并保持独立 Bernoulli$(p)$，所以直接也得到同一计数律。

</div>


## 第二十六章　接触过程的图形表示与自对偶

<div data-mb-solution="ch26-ex01-answer" data-mb-for="ch26-ex01">

从 $A=\{2\}$ 出发，清空 2 的速率为 1，两个空邻居各以速率 $\lambda$ 点亮。故 $\mathscr L f(A)=2\lambda-1$；$g$ 只有在 $2\to1$ 时由 0 变 1，故 $\mathscr Lg(A)=\lambda$。从 $A=\{1,3\}$ 出发，两点独立清空，点亮 2 的总率为 $2\lambda$，故 $\mathscr L f(A)=2\lambda-2$。

</div>

<div data-mb-solution="ch26-ex02-answer" data-mb-for="ch26-ex02">

从 1 出发，第一支箭头点亮 2，之后只有 1 被清空，末态为 $\{2\}$。从 3 出发，则由第二支箭头点亮 2，后清空 3，末态也为 $\{2\}$。从 $\{1,3\}$ 出发，两支箭头均可到 2，随后清去两端，仍为 $\{2\}$。两个单点初态的交集为空，其演化始终为空，但两个末态的交集含 2。末态有公共元素，只代表存在不同的两条路径，不代表存在公共起点。

</div>

<div data-mb-solution="ch26-ex03-answer" data-mb-for="ch26-ex03">

无箭头概率为 $e^{-2\cdot3\cdot(1/2)\log 2}=1/8$；四点各有清空的共同概率为 $(1-1/2)^4=1/16$。独立相乘得 $p_h=1/128$，所以第 10 段末未灭概率至多 $(127/128)^{10}$。不用假设第 1 段末与第 2 段末状态独立：用的是每段钟记录的独立性。

</div>

<div data-mb-solution="ch26-ex04-answer" data-mb-for="ch26-ex04">

设平均时间分别为 $u_1,u_2$。一个占用时：下一次有效跳跃速率为 $1+\lambda$，其中概率 $\lambda/(1+\lambda)$ 进入两个占用，否则进入空集。两个占用时：首次有效清空均值为 $1/2$，之后回到一个占用。因此
$$
 u_1=(1+\lambda)^{-1}+\frac{\lambda}{1+\lambda}u_2,\qquad
 u_2=\tfrac12+u_1 .
$$
解得 $u_1=1+\lambda/2$，$u_2=3/2+\lambda/2$，均随 $\lambda$ 增大。这里可用已证明的有限平均寿命，故运算不需要在两边相减两个无穷量。

</div>

<div data-mb-solution="ch26-ex05-answer" data-mb-for="ch26-ex05">

从 $\{1\}$ 起步，首次把 2 置位的一阶概率是 $at$，两次及以上标记只贡献 $O(t^2)$，故第一个右导数为 $a$。同理由 $\{2\}$ 起步时，1 的占用概率的右导数为 $b$。不相同时二者不是同分布。翻转后速率应改为 $1\to2$ 取 $b$、$2\to1$ 取 $a$，清空率仍为 1。

</div>

## 第二十七章　无限图上的存活与上平稳律

<div data-mb-solution="ch27-ex01-answer" data-mb-for="ch27-ex01">

$\lambda D=4/5$，所以 $\mathbb P(\tau>t)\le \min(1,3e^{-t/5})$。只积分后一项即可得到 $\mathbb E\tau\le15$；若还用概率不超过 1，则在 $5\log 3$ 处分段积分，得到更紧的 $5(1+\log 3)$。两种界都不需要知道初态三点的相对位置。

</div>

<div data-mb-solution="ch27-ex02-answer" data-mb-for="ch27-ex02">

令 $t=2$，则 $\lambda Dt=3$，故上界为 $3^8/8!=729/4480$。任何真实存在的开放路径，在抹掉清空标记后仍存在。这一放松只扩大事件；先在更大事件上取的概率上界，对原事件仍有效。

</div>

<div data-mb-solution="ch27-ex03-answer" data-mb-for="ch27-ex03">

写 $X_y=1_{\{y\in\eta\}}$。固定顶点 $y$ 及其邻点的有效事件率有限，短时展开发生两次及更多相关标记的概率为 $O(t^2)$（可将这些顶点及它们的入箭头钟一并列出）。故平稳时一阶变化率为
$$
 0=-\rho+\lambda\sum_{x\sim y}\mathbb E[(1-X_y)X_x] .
$$
每项至多 $\mathbb E(1-X_y)=1-\rho$，共有 $D$ 项，故 $\rho\le\lambda D(1-\rho)$。移项即得所求。不要求相邻占用独立。

</div>

<div data-mb-solution="ch27-ex04-answer" data-mb-for="ch27-ex04">

同一钟下，$A_t^A=\bigcup_{x\in A} A_t^{\{x\}}$。若 $A$ 有限，各单点的全灭时间几乎处处都有限，取这有限多个时间的最大值后并集为空。无限个时间的上确界可能为无穷：例如 $\lambda=0$、无限图全占用，各初始点独立等一个速率 1 的清空钟。在任意固定整数 $n$，无点仍占用的概率为 $\lim_{m\to\infty}(1-e^{-n})^m=0$。对整数时刻取可数并，并用空集吸收，即知不存在有限全灭时间。

</div>

<div data-mb-solution="ch27-ex05-answer" data-mb-for="ch27-ex05">

两过程共用清空钟，每个有向边共用一只速率 $\lambda_1$ 的箭头钟，给高参数过程再独立加一只速率 $\lambda_2-\lambda_1$ 的箭头钟。每条低参数的允许路径在高参数中仍可走，因此任意相同初态和固定时刻都有低参数占用集合包含于高参数。用双侧钟构造两个 $C_n$、再交所有 $n$，仍保留包含关系。对同一有限坐标递增函数取期望，低参数上平稳律的期望不超过高参数。

</div>


## 第二十八章　复制规则没有变，为什么格点维数改变结局

<div data-mb-solution="ch28-ex01-answer" data-mb-for="ch28-ex01">

未合并的每条线单独以速率 $1/(2d)$ 取每个方向。两线之差朝 $e_j$ 跳可以是第一条朝 $e_j$，或第二条朝 $-e_j$；两者相加得 $1/d$。对任意方向皆如此，故总速率二。对函数 $e^{ik\cdot z}$ 作用生成元，乘子为 $\frac1d\sum_j(e^{ik_j}+e^{-ik_j}-2)=-\psi(k)$。

</div>

<div data-mb-solution="ch28-ex02-answer" data-mb-for="ch28-ex02">

设从 $z$ 出发在零点的累计占据时间为 $O$。首次命中前没有占据，命中后未来占据的条件均值为 $G(0)$，所以 $\mathbb E_zO=\Pr_z(T_z<\infty)G(0)=G(z)$。存在一条给定长度的邻走路径可命中，概率严格正；而第 28.2 节的 $G(0)-G(z)=a(z)>0$ 对 $z\ne0$ 成立，故比值严格小于一。

</div>

<div data-mb-solution="ch28-ex03-answer" data-mb-for="ch28-ex03">

条件于祖先集合，所有初祖颜色为一或全为零的概率是 $p^{C_t(A)}+(1-p)^{C_t(A)}$，对其取期望即得。低维任一对祖先最终相遇，有限点对的并集界给 $\Pr(C_t(A)\ne1)\to0$。全为一的概率趋于 $p$，全为零的概率趋于 $1-p$，故同色概率趋于一，但同色到底是哪色仍有随机性。

</div>

<div data-mb-solution="ch28-ex04-answer" data-mb-for="ch28-ex04">

均值始终为 $p$。给任意 $\varepsilon>0$，取有限距离 $R$ 使远距离的协方差绝对值小于 $\varepsilon$。箱 $B$ 内至多 $|B|\,(2R+1)^d$ 对点相距不超过 $R$（取任一与坐标盒相容的距离，例如最大范数），各项绝对值不超过 $p(1-p)$；远点对的总贡献在除以 $|B|^2$ 后不超过 $\varepsilon$。箱边长趋无穷时近点对项消失，再令 $\varepsilon\downarrow0$ 得方差趋零。

</div>

<div data-mb-solution="ch28-ex05-answer" data-mb-for="ch28-ex05">

由上一题可选同一确定的递增箱序列 $B_j$，使两律下平均值的方差均不超过 $2^{-j}/j^2$。切比雪夫不等式与 Borel–Cantelli 引理给出：在 $\mu_p$ 下这些箱均值几乎处处趋于 $p$，在 $\mu_q$ 下几乎处处趋于 $q$。于是“沿该序列趋于 $p$”是前者的满测事件、后者的零测事件，足以证明互相奇异。

</div>

## 第二十九章　平面终会局部同色，为什么等到最后尤其慢

<div data-mb-solution="ch29-ex01-answer" data-mb-for="ch29-ex01">

在 $z\ge1$，首个跳跃前等候服从率二指数，之后等概率向两边跳，故 $(s+2)h_s(z)=h_s(z-1)+h_s(z+1)$，$h_s(0)=1$。特征方程有一根 $r(s)$ 在 $(0,1)$、另一根为其倒数；有界性排掉大根，再用原点边界及反射对称得 $r(s)^{|z|}$。$r(s)=1-\sqrt s+O(s)$，所以 $1-h_s(z)\sim |z|\sqrt s$（$z\ne0$）。与 $G_s(0)\sim\frac12s^{-1/2}$ 相乘，得 $a(z)=|z|/2$，零点也成立。

</div>

<div data-mb-solution="ch29-ex02-answer" data-mb-for="ch29-ex02">

令 $q_m(k)$ 为从零开始的 $m$ 步位移概率。反射首次命中零之前的路径段，把从 $1$ 到 $j\ge1$ 且中途碰零的路径对应到从 $-1$ 到 $j$ 的全部路径。故避开零而到 $j$ 的概率为 $q_m(j-1)-q_m(j+1)$；求和余下 $q_m(0)+q_m(1)$，恰有一个依奇偶非零，即给定二项式概率。Stirling 公式给该量 $\sim\sqrt{2/(\pi m)}$。连续时间的跳数 $N_t$ 为均值 $2t$ 的泊松变量，且独立于方向；$N_t/(2t)$ 以指数小尾概率落出任意固定相对窗口（可直接用其矩母函数与马尔可夫不等式），所以对离散概率平均仍有 $u_1(t)\sim1/\sqrt{\pi t}$。

</div>

<div data-mb-solution="ch29-ex03-answer" data-mb-for="ch29-ex03">

邻点有限求和可移入已可积的势核表达式。$\mathcal L$ 作用于常数一为零，而作用于 $\cos(k\cdot z)$ 乘上 $-\psi(k)$，因此作用于 $1-\cos(k\cdot z)$ 得 $+\psi(k)\cos(k\cdot z)$，与分母约去。剩下 $(2\pi)^{-d}\int\cos(k\cdot z)\,dk$，由格点傅里叶正交正是 $\mathbf1\{z=0\}$。

</div>

<div data-mb-solution="ch29-ex04-answer" data-mb-for="ch29-ex04">

所有时钟同乘 $b$ 等价于用旧规则观察时间 $bt$。一维首项成为 $2p(1-p)/\sqrt{\pi bt}$，所以系数乘 $b^{-1/2}$；二维近似为 $2\pi p(1-p)/\log(bt)$，与旧首项渐近等价，因为 $\log(bt)=\log t+\log b$。这不意味着二维在有限时间完全不受 $b$ 影响。

</div>

<div data-mb-solution="ch29-ex05-answer" data-mb-for="ch29-ex05">

积分独立指数时钟的密度得 $\Pr_z(T_z>E_s)=s\int_0^\infty e^{-st}u_z(t)\,dt$，即 $(G_s(0)-G_s(z))/G_s(0)$。一维因此为 $2a(z)\sqrt s$ 的首项，二维为 $2\pi a(z)/\log(1/s)$。一维直接代确定时刻的 $1/s$ 会漏掉因子 $\sqrt\pi$：指数观察时钟具有同阶大小的相对波动，不能用其均值取代后再算幂函数的期望。

</div>
