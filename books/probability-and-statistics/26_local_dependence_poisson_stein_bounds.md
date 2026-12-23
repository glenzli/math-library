# 第二十六章　只共享几个邻居的稀有事件，还能不能用 Poisson 数

要数一排小苗里有多少相邻两盆同时发芽，每个计数项都用了两盆记录。两对隔得足够远时毫无关系，相邻的两对却共用中间一盆；不能把上一章的独立乘积直接搬来。可是中间一盆被共用，并不意味着在合适的稀有尺度上 Poisson 近似一定失败。本章把误差拆成邻域中的边际概率乘积，以及真的同时发生的概率；这样就能看出哪些重叠可以忽略，哪些会留下成串的罕见事件。

## 26.1　Poisson 目标有一条离散的检验方程

取 $Z\sim\operatorname{Pois}(\lambda)$，$\lambda>0$。由 $k\mathbb P(Z=k)=\lambda\mathbb P(Z=k-1)$，对有界 $g$ 有 $\mathbb E[\lambda g(Z+1)-Zg(Z)]=0$。若一个函数 $h$ 是事件的指示函数，我们想让 $h(W)-\mathbb Eh(Z)$ 有完全同样的形式，才能把测量分布差的问题换成对 $W$ 的局部操作。

**引理 26.1（一个有界差分的 Stein 解）。** 给定 $\lambda>0$ 和任意 $h=\mathbf1_A$，存在定义于正整数的 $g$ 使
$$
\lambda g(k+1)-kg(k)=h(k)-\mathbb E h(Z),\qquad k\ge0
\tag{26.1}
$$
（$k=0$ 时第二项作零），且 $\sup_{k\ge1}|g(k+1)-g(k)|\le1$。

**证明。** 构造一个由独立寿命支配的进出模型：有 $k$ 个初始个体，各自寿命为速率一的指数分布；新个体以速率 $\lambda$ 的 Poisson 流进入，进入后也有独立速率一寿命。时刻 $t$ 在场数 $Y_t^k$ 有分布 $\operatorname{Bin}(k,e^{-t})+\operatorname{Pois}(\lambda(1-e^{-t}))$，两项独立；新进入者在时刻 $t$ 仍在的概率随入场时刻 $s$ 为 $e^{-(t-s)}$，把它对入流强度积分即得 Poisson 均值。指数无记忆性给其转移半群 $P_t$；从独立 Poisson 初值 $Z$ 开始，初始幸存数为 $\operatorname{Pois}(\lambda e^{-t})$，所以其在场分布仍为 $Z$。

将从 $k$ 和从 $Z$ 开始的两个系统配成同样的新进入者与寿命，当两组初始个体都没有幸存者时，结果就相同。故 $|P_t h(k)-\mathbb E h(Z)|\le(k+\lambda)e^{-t}$。定义
$$
H(k)=-\int_0^\infty [P_t h(k)-\mathbb E h(Z)]\,dt .
$$
该积分绝对收敛且 $|H(k)|\le k+\lambda$。由半群与绝对可积性，
$$
P_sH(k)-H(k)=\int_0^s[P_t h(k)-\mathbb E h(Z)]\,dt.
$$
短时内从 $k$ 出发，恰增一、恰减一的概率一阶分别为 $\lambda s$、$ks$。可用前述分布，将“初始离开”和“新到而仍在”看作独立的二项与 Poisson 变量；两者总数的二阶下降阶乘是 $O_k(s^2)$，与 $H$ 的线性上界一起使两次以上的改动对期望只贡献 $O_k(s^2)$。于是把上式除以 $s$ 后取右极限，得
$$
\lambda[H(k+1)-H(k)]+k[H(k-1)-H(k)]=h(k)-\mathbb E h(Z).
$$
令 $g(k)=H(k)-H(k-1)$（$k\ge1$），得到 (26.1)。

再把从 $k-1,k,k+1$ 开始的系统用相同的基础个体与新进入者耦合，增加的两名初始个体各独立以概率 $e^{-t}$ 存活。若基础在场数为 $Y$，$P_t h(k+1)-2P_t h(k)+P_t h(k-1)$ 因此等于
$$
e^{-2t}\,\mathbb E[h(Y+2)-2h(Y+1)+h(Y)].
$$
括号的绝对值至多二，所以 $|g(k+1)-g(k)|\le\int_0^\infty 2e^{-2t}dt=1$，完成证明。

## 26.2　删掉邻域再补回来，误差从哪里产生

设 $X_i$ 是 Bernoulli 变量，未必相互独立，$p_i=\mathbb E X_i$，$W=\sum_iX_i$，$\lambda=\sum_i p_i$。对每个 $i$ 给一个含 $i$ 的索引邻域 $B_i$，要求 $X_i$ 独立于邻域外的**整个向量** $(X_j)_{j\notin B_i}$。不要求邻域内的变量独立，两两不相关也不能替代这里的向量独立。

**定理 26.2（局部依赖的 Chen–Stein 界）。** 定义
$$
b_1=\sum_i \sum_{j\in B_i}p_i p_j,\qquad
b_2=\sum_i \sum_{j\in B_i\setminus\{i\}}\mathbb E(X_iX_j).
$$
则
$$
d_{\rm TV}(\mathcal L(W),\operatorname{Pois}(\lambda))\le b_1+b_2 .
\tag{26.2}
$$

**证明。** 若 $\lambda=0$，所有 Bernoulli 变量几乎必然为零，结论直接成立。否则用引理 26.1 比较事件 $A$ 的概率。记 $W_i=\sum_{j\notin B_i}X_j$。独立性给 $\mathbb E[X_i g(W_i+1)]=p_i\mathbb E g(W_i+1)$，故
$$
\mathbb P(W\in A)-\mathbb P(Z\in A)
=\sum_i p_i\,\mathbb E[g(W+1)-g(W_i+1)]
-\sum_i\mathbb E[X_i(g(W)-g(W_i+1))].
$$
第一项中，$W+1$ 与 $W_i+1$ 的差是 $\sum_{j\in B_i}X_j$，用差分界后总贡献至多 $b_1$。第二项只有在 $X_i=1$ 时有贡献，此时 $W-(W_i+1)=\sum_{j\in B_i\setminus\{i\}}X_j\ge0$，且两处的 $g$ 都在正整数上评价。再用差分界并求期望，得到 $b_2$。对所有 $A$ 取上确界得结论。

$b_1$ 衡量邻居仅按边际偶遇的体量，$b_2$ 衡量实际上同时出现的体量。界不超过一时才有实用的上界意义；此处给的是简洁的常数一版本，未用更精细的、随 $\lambda$ 大小改善的差分界。

## 26.3　重叠的相邻对也可以有 Poisson 极限

令 $Y_1,\ldots,Y_n$ 相互独立且为 Bernoulli$(p)$，取 $X_i=Y_iY_{i+1}$，$1\le i\le m=n-1$。此处“成功”的单位是连续两盆都冒芽。$B_i$ 只需取范围内的 $i-1,i,i+1$；更远的 $X_j$ 用的原始 $Y$ 与 $X_i$ 的两个位置完全不交，所以满足整个向量独立。

每个 $p_i=p^2$，两个相邻指标同时成功要三盆冒芽，故 $\mathbb E(X_iX_{i+1})=p^3$。用有序邻居计数得到
$$
\lambda=mp^2,\qquad b_1=(3m-2)p^4,\qquad b_2=2(m-1)p^3
\quad(m\ge1).
$$
当 $p=c/\sqrt n$（只考虑 $p\le1$ 的样本量）时，$\lambda\to c^2$，$b_1=O(n^{-1})$、$b_2=O(n^{-1/2})$。再用[上一章](25_poisson_binomial_and_coupling_bounds.md)对 Poisson 均值变动的配对，得 $W$ 在总变差下趋于 $\operatorname{Pois}(c^2)$。即使有重叠，只要三连发的总机会也随样本量消失，计数的 Poisson 近似仍成立；若邻居总在一起发生，$b_2$ 就可能根本不消失。

## 习题

[查看本章题解](SOLUTIONS.md#第二十六章)

<div data-mb-exercise="ch26-ex01">

**练习 26.1。** 对六盆相互独立的苗，单盆冒芽概率 $p=0.1$，数相邻两个都冒芽的对数。算出 Poisson 均值、$b_1,b_2$ 与事件“至少一对”的误差上界。

</div>

<div data-mb-exercise="ch26-ex02">

**练习 26.2。** 将相邻对改为连续三盆皆冒芽的窗口，设 $n\ge5$。给出合适的依赖邻域与 $b_1,b_2$，并证明当 $p=c n^{-1/3}$ 时，总窗口数在总变差下趋于 $\operatorname{Pois}(c^3)$。

</div>

<div data-mb-exercise="ch26-ex03">

**练习 26.3。** $n\ge3$，以概率 $q=n/[2(n-1)]$ 从 $n$ 个位置均匀选恰好两个标记，否则一个都不选，令 $X_i$ 为是否入选。证明任意两个 $X_i$ 独立，但取 $B_i=\{i\}$ 不满足定理要求。若错误地这么取，会得到怎样明显不对的极限？

</div>

<div data-mb-exercise="ch26-ex04">

**练习 26.4。** 有 $n$ 组，每组两个指标，两者都等于同一个 Bernoulli$(1/(2n))$；各组相互独立。为每个指标取其所在组作邻域，求 $\lambda,b_1,b_2$。用总数的奇偶性给出它与相应 Poisson 分布不可能趋近的正下界。

</div>

<div data-mb-exercise="ch26-ex05">

**练习 26.5。** 当所有指标相互独立时，取最小的邻域，证明 (26.2) 恢复 (25.2) 的平方和上界。上一章的逐项配对还多保留了哪一项精度？

</div>

## 继续阅读

Louis H. Y. Chen，[Poisson Approximation for Dependent Trials](https://doi.org/10.1214/aop/1176996359)，The Annals of Probability，1975。
