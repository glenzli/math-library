# 第四章　两个随机积分之间怎样计算协方差

把同一条 Brownian 路径上前后两个等长时段的增量记为 $U$ 和 $V$。一个积分给两段都配上权重 $1$，得到 $U+V$；另一个把第二段的权重换成 $-1$，得到 $U-V$。两者读的是同样的增量，协方差却为零：第一段的正贡献恰好被第二段的负贡献抵消了。

现在让第二段的权重根据第一段的读数来选。刚才按段计算的办法还管用吗？如果我们已经站在第一段末尾，知道了第一段的读数，那么对后面一段的计算又会怎样改变？关键在于分清两件事：一个权重在对应的增量到来之前已经确定，不代表它在我们开始计算时就已经知道。第三章让单个积分随系数在平方平均中收敛。现在要看，两个积分各自收敛以后，它们的乘积还能保留什么计算规则。

## 4.1 从一个积分的等距到两个积分的协方差

固定有限时长 $T>0$。设 $B$ 是滤过概率空间 $(\Omega,\mathcal F,(\mathcal F_u)_{0\le u\le T},\mathbb P)$ 上关于该滤过的一维标准 Brownian 运动。特别地，对确定时刻 $a<b$，$B_b-B_a$ 独立于整个 $\mathcal F_a$，且服从 $N(0,b-a)$。以下把平方可积的 $\mathcal F_a$-可测随机变量的空间简写为 $L^2(\mathcal F_a)$。

**定义 4.1（被积过程的范围与区间积分）。** 沿用第三章定义 3.1：简单适应过程的网格是确定的，格 $(t_i,t_{i+1}]$ 上的系数属于 $L^2(\mathcal F_{t_i})$；$\mathcal H_T$ 是这些过程在 $L^2(\mathbb P\otimes du)$ 中的闭包。以下将第 3.1 节的过程范数 $\|H\|_T=(\mathbb E\int_0^T |H_u|^2\,du)^{1/2}$ 写为 $\|H\|_{2,T}$。记 $I=I_T$ 为定理 3.2 的实线性等距延拓。对确定的 $0\le s\le t\le T$，将命题 3.3 的 $Z_{s,t}(H)$ 记为
$$
I_{s,t}(H)=I(\mathbf 1_{(s,t]}H),\qquad I_t(H)=I_{0,t}(H).
$$
按命题 3.3，这一截取不放大过程范数，$I_{s,t}(H)=I_t(H)-I_s(H)$，$I_t(H)$ 有 $\mathcal F_t$-可测的版本，且 $\mathbb E[I_{s,t}(H)\mid\mathcal F_s]=0$。这里不要求 $\mathcal F_0$ 平凡。

只知道两个积分各自的平方均值，还算不出它们的交叉项。但如果也能计算它们的和与差，就可以用平方差把交叉项取出来。

**命题 4.2（积分的极化恒等式）。** 在上述 Brownian 滤过下，设 $H,K\in\mathcal H_T$。对任意确定时刻 $0\le s\le t\le T$，
$$
\operatorname{Cov}\bigl(I_{s,t}(H),I_{s,t}(K)\bigr)
=\mathbb E[I_{s,t}(H)I_{s,t}(K)]
=\mathbb E\int_s^t H_uK_u\,du.
$$

**证明。** 两个积分的乘积由 Cauchy–Schwarz 不等式可积；同样有 $\mathbb E\int_s^t |H_uK_u|\,du\le\|H\|_{2,T}\|K\|_{2,T}$。对两个端点都取 $s,t$ 的情形，练习 3.1 已经用定理 3.2 的实线性和等距作过极化，给出最后一个等号。再由命题 3.3 的零条件均值取全期望，两积分均值都为零，所以交叉矩就是协方差。$s=t$ 时两边都为零。

## 4.2 对齐网格，再看哪些乘积会留下

要看清条件期望的作用，先把两套阶梯系数写在同一张网格上。原来的网格不同也无妨：取两套分点的并集。每个细分段沿用原段的系数，且细分段的左端不会早于原段的左端，所以适应性不变。

**命题 4.3（共同网格上的条件二阶交叉矩）。** 设 $B$ 是关于 $(\mathcal F_u)$ 的标准 Brownian 运动，$0\le s=t_0<\cdots<t_m=t\le T$ 是确定网格。对每个 $0\le i<m$，取 $\xi_i,\eta_i\in L^2(\mathcal F_{t_i})$，记 $\Delta_i B=B_{t_{i+1}}-B_{t_i}$、$d_i=t_{i+1}-t_i$。则几乎处处有
$$
\mathbb E\left[
 \left(\sum_{i=0}^{m-1}\xi_i\Delta_i B\right)
 \left(\sum_{i=0}^{m-1}\eta_i\Delta_i B\right)
 \,\middle|\,\mathcal F_s
\right]
=\sum_{i=0}^{m-1}d_i\,\mathbb E[\xi_i\eta_i\mid\mathcal F_s].
$$
$s=t$ 时按空和理解，等式仍成立。

**证明。** 记 $X_i=\xi_i\Delta_i B$、$Y_i=\eta_i\Delta_i B$。由增量与左端信息的独立性，$\mathbb E|X_i|^2=d_i\mathbb E|\xi_i|^2$，$Y_i$ 同理。因此每个乘积 $X_iY_j$ 都可积。

下面用到独立性的一条条件期望规则：若 $A\in L^1(\mathcal G)$，可积随机变量 $Z$ 独立于 $\mathcal G$，则 $\mathbb E[AZ\mid\mathcal G]=A\mathbb E Z$。独立性给出 $\mathbb E|AZ|=\mathbb E|A|\mathbb E|Z|$；对每个 $D\in\mathcal G$，用 $\mathbf 1_D A$ 与 $Z$ 的独立性检验积分，就得到这条规则。

若 $i<j$，则 $X_i$ 在时刻 $t_{i+1}$ 已可测，所以 $X_i\eta_j$ 是 $\mathcal F_{t_j}$-可测且可积的。对最晚的增量 $\Delta_j B$ 用上述规则，得到
$$
\mathbb E[X_iY_j\mid\mathcal F_{t_j}]=0.
$$
再用塔式法则，给定 $\mathcal F_s$ 的条件期望也是零。若 $j<i$，则用同一规则把 $Y_j\xi_i$ 留在 $\mathcal F_{t_i}$ 中，对 $\Delta_i B$ 取条件平均，仍得零。

若 $i=j$，$\xi_i\eta_i$ 可积且在左端可测。此时用规则处理的是 $(\Delta_i B)^2$，其均值为 $d_i$，于是
$$
\mathbb E[X_iY_i\mid\mathcal F_{t_i}]=d_i\xi_i\eta_i.
$$
再给定 $\mathcal F_s$，并对展开式中的所有项求和，就得到结论。

不同段相乘时，最晚的增量只出现一次，可以在它到来之前把它平均掉。同一段相乘时，留下的却是增量的平方均值。第一段的系数在 $s$ 已知，可以直接使用；后面各段的系数虽能赶在各自的增量之前选定，却未必在 $s$ 已知。因此要对**系数的乘积**再取一次条件期望。

## 4.3 逼近以后，条件公式还成立吗

两列积分都在 $L^2$ 中收敛，并不意味着它们的乘积也要在 $L^2$ 中收敛。对条件期望来说，$L^1$ 收敛就够了，而两个因子的平方可积性恰好能控制这个误差。

**命题 4.4（闭包中的条件二阶交叉矩）。** 在上述 Brownian 滤过下，设 $H,K$ 属于定义 4.1 的闭包 $\mathcal H_T$。对每对确定时刻 $0\le s\le t\le T$，有
$$
\mathbb E[I_{s,t}(H)I_{s,t}(K)\mid\mathcal F_s]
=\mathbb E\left[\int_s^t H_uK_u\,du\,\middle|\,\mathcal F_s\right]
\quad\text{几乎处处}.
$$
两端都是 $L^1(\mathcal F_s)$ 随机变量；$s=t$ 时两端均为零。

**证明。** 这也是命题 3.3 式 (3.3) 中条件二阶矩的极化：将它分别用于 $H+K$ 和 $H-K$，相减后再除以 $4$。下面直接把命题 4.3 的共同网格公式推到闭包，以便把两种乘积的极限都核对清楚。分别选简单适应过程 $H_n,K_n$，使它们在 $\|\cdot\|_{2,T}$ 下趋于 $H,K$。对每个 $n$，合并两套网格，并添入 $s,t$。命题 4.3 应用于 $s$ 到 $t$ 的各段，给出所求等式在 $H_n,K_n$ 上的版本，因为分段系数乘积乘以段长之和正是 $\int_s^t H_n(u)K_n(u)\,du$。

记 $X_n=I_{s,t}(H_n)$、$Y_n=I_{s,t}(K_n)$，极限对应记为 $X,Y$。由 §3.2 的等距和截断不放大距离，$X_n\to X$、$Y_n\to Y$ 均在 $L^2$ 中成立。将乘积之差拆成两项，再用 Cauchy–Schwarz 不等式，得到
$$
\|X_nY_n-XY\|_1
\le \|X_n-X\|_2\|Y_n\|_2+\|X\|_2\|Y_n-Y\|_2
\longrightarrow 0.
$$
对时间积分，在概率与时间的乘积空间上使用同一个不等式：
$$
\left\|\int_s^t (H_nK_n-HK)\,du\right\|_1
\le \|H_n-H\|_{2,T}\|K_n\|_{2,T}
   +\|H\|_{2,T}\|K_n-K\|_{2,T}
\longrightarrow 0.
$$
两处都用到了收敛列的范数有界。最后，条件期望在 $L^1$ 中不放大距离，因为 $|\mathbb E[Z\mid\mathcal F_s]|\le \mathbb E[|Z|\mid\mathcal F_s]$。因此可以对简单过程的等式取 $L^1$ 极限，得到结论。

由 §3.3，给定 $\mathcal F_s$，两段未来积分的条件均值都是零，所以命题 4.4 算出的也是它们的条件协方差。如果问的是两个终值 $I_t(H),I_t(K)$ 给定 $\mathcal F_s$ 的条件协方差，答案仍是同一个右端：减去各自的条件均值 $I_s(H),I_s(K)$，剩下的正是这两段未来积分。

## 4.4 共用一个增量，也可以不相关

**例题 4.5（协方差为零但不独立）。** 取 $T=2$，令 $U=B_1$、$V=B_2-B_1$。设 $p=\mathbb P(U>1)$、$A=\mathbf 1_{\{U>1\}}-p$。取
$$
H_u=\mathbf 1_{(1,2]}(u),\qquad K_u=A\mathbf 1_{(1,2]}(u).
$$
则 $X=I_2(H)$ 与 $Y=I_2(K)$ 使用同一个 Brownian 增量，协方差为零，但并不独立。

**解。** $A$ 有界且在时刻 $1$ 已知，所以 $H,K$ 都是简单适应过程。按简单积分的定义，$X=V$、$Y=AV$。由命题 4.2，协方差为 $\mathbb E A=0$。若在时刻 $1$ 计算，命题 4.3 则给出 $\mathbb E[XY\mid\mathcal F_1]=A$：无条件的零来自对不同过去取平均，并不是每一种过去都给出零。

为检验独立性，看两个积分的平方。$V$ 与 $A$ 独立，且 $\mathbb E V^2=1$、$\mathbb E V^4=3$。后一式在反例 1.8 中已由正态密度的分部积分算出。于是
$$
\mathbb E[X^2Y^2]=3p(1-p),\qquad
\mathbb E[X^2]\mathbb E[Y^2]=p(1-p).
$$
正态密度处处为正，所以 $0<p<1$。两个数不同，而独立会使它们相等。

这个例子也说明命题 4.4 右端的条件期望不能省去。取 $s=0,t=2$，时间积分是 $A$ 本身。由于 $U$ 独立于 $\mathcal F_0$，给定 $\mathcal F_0$ 的交叉矩为零，而 $A$ 几乎处处不为零。

**反例 4.6（有界也不能代替适应性）。** 取 $T=1$，令 $C=\mathbf 1_{\{|B_1|>2\}}$，在 $(0,1]$ 上取 $H_u=C$、$K_u=1$。这两个过程有界，但若不检查左端信息，直接把一格的求和规则套上去，所得 $CB_1$ 和 $B_1$ 的协方差并不等于 $\mathbb E\int_0^1 H_uK_u\,du$。

**证明。** 因 $\mathbb E B_1=0$，这两个形式和的协方差为 $\mathbb E[CB_1^2]$。在 $C=1$ 的事件上，$B_1^2>4$，且该事件有正概率，所以 $\mathbb E[CB_1^2]>\mathbb E C$，而右边的时间积分取期望恰是 $\mathbb E C$。

事实上，$H$ 也不属于定义 4.1 的闭包。令 $q=\mathbb E[C\mid\mathcal F_{1/2}]$。给定 $\mathcal F_{1/2}$，$B_1$ 是 $B_{1/2}$ 加上一个独立的 $N(0,1/2)$ 增量，故 $0<q<1$ 几乎处处。任取简单适应过程 $J$，当 $0<u\le 1/2$ 时，$J_u$ 是 $\mathcal F_{1/2}$-可测的。展开平方，并用 $\mathbb E[C-q\mid\mathcal F_{1/2}]=0$ 消去交叉项，得
$$
\mathbb E|C-J_u|^2
=\mathbb E[q(1-q)]+\mathbb E|q-J_u|^2
\ge \mathbb E[q(1-q)].
$$
在前半段积分，得到 $\|H-J\|_{2,1}^2\ge \tfrac12\mathbb E[q(1-q)]>0$。这个下界与网格无关。上面的形式和因此不能当作第三章构造的积分。

## 习题

[查看本章题解](SOLUTIONS.md#第四章)

<div data-mb-exercise="ch04-ex01">

**练习 4.1（两个网格）。** 取 $T=3$，设
$$
H_u=2\mathbf 1_{(0,1]}(u)-\mathbf 1_{(1,3]}(u),\qquad
K_u=2\mathbf 1_{(0,2]}(u)+3\mathbf 1_{(2,3]}(u).
$$
写出一个兼顾两套系数与时刻 $3/2,5/2$ 的共同网格。计算 $I_3(H)$ 与 $I_3(K)$ 的协方差，以及两者在 $(3/2,5/2]$ 上的区间积分给定 $\mathcal F_{3/2}$ 的条件交叉矩。

</div>

<div data-mb-exercise="ch04-ex02">

**练习 4.2（途中更新的两个权重）。** 取 $T=3$，令 $U=B_1$、$V=B_2-B_1$。$H,K$ 在 $(0,1]$ 上均为零，在 $(1,2]$ 上分别取 $1+U,1-U$，在 $(2,3]$ 上分别取 $U+V,U-V$。计算
$$
\mathbb E[I_{1,3}(H)I_{1,3}(K)\mid\mathcal F_1],
\qquad
\mathbb E[I_{2,3}(H)I_{2,3}(K)\mid\mathcal F_2].
$$
说明在第一问中，为什么不能把最后一段的两个系数各自对 $\mathcal F_1$ 取条件均值，再相乘。

</div>

<div data-mb-exercise="ch04-ex03">

**练习 4.3（不是阶梯的两套系数）。** 设 $H_u=u$、$K_u=B_u^2-u$，其中 $0\le u\le T$。用确定网格上的左端值逼近，证明 $H,K\in\mathcal H_T$。然后对确定时刻 $0\le s\le t\le T$，计算 $\mathbb E[I_{s,t}(H)I_{s,t}(K)\mid\mathcal F_s]$。

</div>

<div data-mb-exercise="ch04-ex04">

**练习 4.4（已经走完的一段怎样进入乘积）。** 设 $H,K\in\mathcal H_T$。对确定时刻 $0\le s\le t\le T$，证明
$$
\mathbb E[I_t(H)I_t(K)\mid\mathcal F_s]
=I_s(H)I_s(K)+\mathbb E\left[\int_s^t H_uK_u\,du\,\middle|\,\mathcal F_s\right].
$$
再证明 $M_t=I_t(H)I_t(K)-\int_0^t H_uK_u\,du$ 是关于 $(\mathcal F_t)$ 的鞅。说明时间积分为何在时刻 $t$ 可取 $\mathcal F_t$-可测的版本。

</div>
