# 第一章　连续观测怎样控制事件概率

一份质量集中在 $1/n$ 的概率律，在数轴上逐渐靠近集中在 $0$ 的概率律。用任意有界连续函数观察，两者的读数越来越接近。但若记录的事件是「恰好等于零」，每个有限的 $n$ 都读到零，极限律读到的却是 $1$。从连续观测推断事件概率时，事件的边界上是否堆着质量，决定了这一步能走多远。

## 1.1　从连续测试到距离函数

设 $(S,d)$ 为非空度量空间，$\mathcal B(S)$ 是由开集生成的 Borel $\sigma$-代数，$\mu,\mu_n$ 都是其上的概率测度。对有界可测的实值函数 $f$，记 $\mu f=\int_S f\,\mathrm d\mu$。若对每个有界连续 $f\colon S\to\mathbb R$ 都有 $\mu_nf\to\mu f$，记作 $\mu_n\Rightarrow\mu$，称为弱收敛。随机元的依分布收敛即其概率律弱收敛，可以比较来自不同概率空间的随机元。

为读取闭集 $F$ 的概率，设 $F\ne\varnothing$ 并记 $d(x,F)=\inf_{y\in F}d(x,y)$。给定 $x,x'$，三角不等式对每个 $y\in F$ 成立，由此得 $d(x,F)\le d(x,x')+d(x',F)$。交换 $x,x'$ 得到 $d(\cdot,F)$ 是 $1$-Lipschitz。由于 $F$ 闭，$d(x,F)=0$ 当且仅当 $x\in F$。后一断言可由选择一列 $y_k\in F$、$d(x,y_k)\to0$ 直接看出。

因此对整数 $m\ge1$，函数 $f_m(x)=\max(0,1-md(x,F))$ 取值于 $[0,1]$，为 $m$-Lipschitz，且逐点下降到 $\mathbf1_F$。它在 $F$ 上取 $1$，离开 $F$ 足够远时取 $0$。缩小两者之间的过渡带，就能把有界连续测试的极限转成闭集概率的单侧估计。

## 1.2　Portmanteau 定理

对 $A\in\mathcal B(S)$，以 $A^\circ,\overline A,\partial A$ 分别记内部、闭包、边界，其中 $\partial A=\overline A\setminus A^\circ$。若 $\mu(\partial A)=0$，称 $A$ 为 $\mu$ 的连续性集。

**定理 1.1（Portmanteau 等价）。** 对上述任意度量空间和 Borel 概率测度 $\mu_n,\mu$，下列条件等价。

1. $\mu_n\Rightarrow\mu$。
2. 对每个有界 Lipschitz 函数 $f\colon S\to\mathbb R$，$\mu_nf\to\mu f$。
3. 对每个闭集 $F\subseteq S$，$\limsup_{n\to\infty}\mu_n(F)\le\mu(F)$。
4. 对每个开集 $G\subseteq S$，$\liminf_{n\to\infty}\mu_n(G)\ge\mu(G)$。
5. 对每个 $\mu$ 的连续性集 $A\in\mathcal B(S)$，$\mu_n(A)\to\mu(A)$。

**证明。** （1）推出（2），因为 Lipschitz 函数连续。若（2）成立，对非空闭集 $F$ 取 1.1 节的 $f_m$，先在固定 $m$ 时让 $n\to\infty$，

$$
\limsup_{n\to\infty}\mu_n(F)\le\lim_{n\to\infty}\mu_nf_m=\mu f_m .
$$

再令 $m\to\infty$，由控制收敛得到闭集界。空集的界直接成立。条件（3）与（4）互推，由取补集及各测度总质量为 $1$。同时使用它们，得到

$$
\mu(A^\circ)\le\liminf_{n\to\infty}\mu_n(A)
\le\limsup_{n\to\infty}\mu_n(A)\le\mu(\overline A).
$$

当 $\mu(\partial A)=0$ 时，两端都等于 $\mu(A)$，所以得（5）。

最后由（5）证明（1）。将任意有界连续函数加一个常数，可假定 $0\le f\le M$，其中 $M<\infty$。对每个实数 $t$，超水平集 $\{f>t\}$ 的边界包含在 $\{f=t\}$ 内。因为 $f(x)>t$ 时 $x$ 有一个全部位于超水平集内的邻域，$f(x)<t$ 时也有一个全部位于集外的邻域。$\mu(f=t)>0$ 的 $t$ 至多可数。事实上对每个整数 $k\ge1$，质量至少 $1/k$ 的水平集至多 $k$ 个，而所有正质量水平集都能收入其中某一组。于是几乎每个 $t\in[0,M]$ 都有 $\mu_n(f>t)\to\mu(f>t)$。

逐点恒等式 $f(x)=\int_0^M\mathbf1_{\{t<f(x)\}}\,\mathrm dt$ 与 Tonelli 定理给出

$$
\mu_n f=\int_0^M\mu_n(f>t)\,\mathrm dt,\qquad
\mu f=\int_0^M\mu(f>t)\,\mathrm dt .
$$

被积函数在 $[0,M]$ 上都由 $1$ 控制，再用控制收敛便得 $\mu_nf\to\mu f$。减去先前加上的常数即可恢复原函数。

在任意度量空间里，上述定理只用闭集附近的距离测试和概率测度的积分性质。特别地，若同一列概率律分别弱收敛到 $\mu$ 和 $\nu$，每个有界连续函数在二者下的积分都相同。将 $f_m$ 用于任意非空闭集 $F$ 并让 $m$ 增长，得到 $\mu(F)=\nu(F)$，空集也有相等概率。闭集对有限交封闭并生成 $\mathcal B(S)$，由有限测度在生成族上的唯一性得 $\mu=\nu$。

回到开头的例子，记 $\delta_a$ 为点 $a$ 的 Dirac 概率。$\delta_{1/n}\Rightarrow\delta_0$ 由 $f(1/n)\to f(0)$ 得到。但对闭集 $\{0\}$，$\limsup_n\delta_{1/n}(\{0\})=0<1$。对开集 $(0,2)$，$\liminf_n\delta_{1/n}((0,2))=1>0$。在这两个例子中，$0$ 都落在事件边界上，恰好承载了极限的全部质量。

## 1.3　连续性集怎样经过映射

对于 $C([0,1])$ 上的概率律，可以问一条路径的最大值有多高。最大值函数在一致距离下连续，因为两条路径的最大值之差不超过它们的最大逐点差。若观测函数在少数输入点有突变，只要极限律不给这些输入分配质量，连续性集仍可将弱收敛传给观测的输出。

**推论 1.2（几乎处处连续映射）。** 设 $T$ 为度量空间，$g\colon S\to T$ 为 Borel 映射，$D_g\subseteq S$ 是它的不连续点集。若 $\mu_n\Rightarrow\mu$ 且 $\mu(D_g)=0$，则推前概率 $g_\#\mu_n\Rightarrow g_\#\mu$，其中 $(g_\#\mu)(B)=\mu(g^{-1}(B))$ 对 $B\in\mathcal B(T)$ 定义。

**证明。** $g$ 的连续点集可以写成 $\bigcap_{k\ge1}U_k$，其中 $U_k$ 是所有像的直径小于 $1/k$ 的非空开集的并。连续点都有这样的邻域。若一个点属于每个 $U_k$，则对每个 $k$ 至少有一个含该点的邻域，使像中任意值与该点的像相距小于 $1/k$，故 $g$ 在该点连续。因此 $D_g$ 为 Borel 集。

取 $g_\#\mu$ 的任意连续性集 $B$，令 $A=g^{-1}(B)$。若 $x\notin D_g\cup g^{-1}(\partial B)$，则 $g$ 在 $x$ 连续，而且 $g(x)$ 在 $B^\circ$ 或 $(T\setminus B)^\circ$ 中。$x$ 因此有邻域完全包含在 $A$ 或它的补集中，故

$$
\partial A\subseteq D_g\cup g^{-1}(\partial B).
$$

右侧在 $\mu$ 下概率为零。用定理 1.1 于 $A$，得到 $(g_\#\mu_n)(B)\to(g_\#\mu)(B)$。再用定理 1.1 于 $T$，即得结论。

例如有 $C([0,1])$ 中路径的弱收敛，就可用这个推论推出最大值的弱收敛，再在极限最大值分布的连续点读取超限概率。若连路径的候选极限律都没有，首先要回答的是能否抽出一列收敛律。这需要同时控制整个序列把多少质量放在共同的紧集上。

## 习题

<div data-mb-exercise="weak-01-01">

**1.1　来回靠近的点质量。** 在 $\mathbb R$ 上令 $\mu_n=\delta_{(-1)^n/n}$。证明 $\mu_n\Rightarrow\delta_0$，再分别比较 $A=(-\infty,0]$、$B=(0,\infty)$、$C=(-1,1)$ 的概率。指出其中的连续性集，并核对对开集和闭集的单侧界。

</div>

<div data-mb-exercise="weak-01-02">

**1.2　厚化闭集的量化估计。** 对 Borel 概率 $\mu,\nu$ 记 $D(\mu,\nu)=\sup_f|\mu f-\nu f|$，其中 $f$ 的上确界范数和 Lipschitz 常数均不超过 $1$。对非空闭集 $F$、$\varepsilon>0$，记 $F^\varepsilon=\{x:d(x,F)<\varepsilon\}$。证明 $\mu(F)\le\nu(F^\varepsilon)+\max(1,\varepsilon^{-1})D(\mu,\nu)$。

</div>

<div data-mb-exercise="weak-01-03">

**1.3　门槛测量。** 若 $\mu_n\Rightarrow\mu$ 于 $\mathbb R$，取 $g_a(x)=\mathbf1_{\{x>a\}}$。在 $\mu(\{a\})=0$ 时，写出输出概率的极限。再给出一个在 $\mu(\{a\})>0$ 时输出律不收敛到 $(g_a)_\#\mu$ 的例子。

</div>

<div data-mb-exercise="weak-01-04">

**1.4　可数离散空间。** 在 $\mathbb N_0$ 的离散度量下，证明若 $\mu_n(\{k\})\to\mu(\{k\})$ 对每个 $k$ 成立且 $\mu$ 是概率，则 $\mu_n\Rightarrow\mu$，且 $\sum_{k\ge0}|\mu_n(\{k\})-\mu(\{k\})|\to0$。说明假定极限质量总和为 $1$ 的作用。

</div>

<div data-mb-exercise="weak-01-05">

**1.5　很轻的尾部与很大的矩。** 令 $\mu_n=(1-1/n)\delta_0+(1/n)\delta_{n^2}$。证明它弱收敛，算出一阶绝对矩，再对每个固定 $R>0$ 估计在 $\min(|x|,R)$ 下的读数。比较先取 $n\to\infty$ 与先取 $R\to\infty$ 的结果。

</div>
