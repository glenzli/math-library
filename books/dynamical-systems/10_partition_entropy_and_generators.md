# 第十章　看得越来越久，每一步究竟多知道多少

给圆周分两半，再记录一条轨道每一步落在哪半边。同样是一串零一标签，可能像独立抛币一样每步新增一比特，也可能只是在反复揭示同一个未知起始角度。有限的观察规则叫分割；它给出的整段名字是一份新的信源。这个办法能用熵量出长期新增的信息，并说明为什么有时只要检查一份能分辨全状态的观察规则，不必对所有分割重复计算。

## 10.1 分割在每一个时间点上多开一条记录

设 $T$ 保持概率测度 $\mu$。对有限可测分割 $\mathcal P=\{P_1,\ldots,P_k\}$，写
$$
H(\mathcal P)=-\sum_i\mu(P_i)\log_2\mu(P_i)
$$
（零权项取零）。两分割的联合 $\mathcal P\vee\mathcal Q$ 由非空交集组成，是同时记录两种标签。记
$$
\mathcal P^{(n)}=\bigvee_{j=0}^{n-1}T^{-j}\mathcal P,\qquad
h(T,\mathcal P)=\lim_{n\to\infty}\frac{H(\mathcal P^{(n)})}{n}.
\tag{10.1}
$$
块名的分布取自同一个起始点按 $\mu$ 随机，而不是对每个时间重新独立抽点。Kolmogorov–Sinai 熵定义为 $h_\mu(T)=\sup_\mathcal P h(T,\mathcal P)$，上确界在所有有限可测分割上取。

**命题 10.1（分割的熵率总存在）。** 对每个有限 $\mathcal P$，式（10.1）的极限存在，且等于 $\inf_{m\ge1}H(\mathcal P^{(m)})/m$。

**证明。** 利用熵链式法则及保测性，
$$
H(\mathcal P^{(n+m)})\le H(\mathcal P^{(n)})+
 H(T^{-n}\mathcal P^{(m)})=H(\mathcal P^{(n)})+H(\mathcal P^{(m)} .
$$
因此块熵非负且次可加。固定 $m$，写 $n=qm+r$，$0\le r<m$；反复用上式得 $H(\mathcal P^{(n)})\le q H(\mathcal P^{(m)})+H(\mathcal P^{(r)})$，空块的熵取零。除以 $n$ 并令 $n\to\infty$，因为 $r$ 有界，上极限不超过 $H(\mathcal P^{(m)})/m$。下极限自动不低于所有比值的下确界。再对 $m$ 取下确界即得。

## 10.2 两种观察规则只错少量标签时怎样比较

对分割 $\mathcal P,\mathcal Q$ 的标签随机变量 $I,J$，记 $H(\mathcal P\mid\mathcal Q)=H(I\mid J)$，即知道 $\mathcal Q$ 的标签剩下多少平均不确定性。

**引理 10.2（熵率比较与标签近似）。** 有
$$
h(T,\mathcal P)\le h(T,\mathcal Q)+H(\mathcal P\mid\mathcal Q).
\tag{10.2}
$$
若用 $\mathcal Q$ 的标签预测 $\mathcal P$ 的标签，误判率为 $e$，且 $\mathcal P$ 有 $k\ge2$ 个标签，则
$$
H(\mathcal P\mid\mathcal Q)\le h_2(e)+e\log_2(k-1)
\tag{10.3}
$$
（$h_2$ 为二元熵）。若只有一个标签，则条件熵恒为零。

**证明。** 链式法则及“条件更多不会增大条件熵”给
$$
H(\mathcal P^{(n)}\mid\mathcal Q^{(n)})
 \le\sum_{j=0}^{n-1}H(T^{-j}\mathcal P\mid T^{-j}\mathcal Q)
 =nH(\mathcal P\mid\mathcal Q).
$$
又 $H(\mathcal P^{(n)})\le H(\mathcal Q^{(n)})+H(\mathcal P^{(n)}\mid\mathcal Q^{(n)})$，除以 $n$ 即得式（10.2）。证明式（10.3）时，记 $\widehat I$ 为由 $J$ 给出的预测，$E=\mathbf1_{\{I\ne\widehat I\}}$。知道 $J$ 已知 $\widehat I$，故
$H(I\mid J)\le H(I\mid\widehat I)\le H(E)+H(I\mid E,\widehat I)$。无误判时条件熵为零，有误判时真标签只可能是剩余的 $k-1$ 个，故该条件熵至多 $e\log_2(k-1)$。再加上 $H(E)=h_2(e)$ 即得。这个比较处理的是平均误判概率，不需要两个分割的每一对标签都完全对应。

## 10.3 一份能生成全状态的观察就够了吗

说有限分割 $\mathcal Q$ 是**前向生成分割**，意为所有 $\mathcal Q^{(m)}$ 的原子生成整个 $\mathcal B$（允许忽略零测集）。也就是说，看够多的未来标签，可以在测度意义上恢复任一可测事件。这里只用前向标签，允许 $T$ 不可逆；不要把另一些需要正负时间都用到的生成分割直接替代进来。

**定理 10.3（有限前向生成分割的熵）。** 若 $\mathcal Q$ 满足上述生成条件，则 $h_\mu(T)=h(T,\mathcal Q)$。

**证明。** 首先，$\mathcal Q^{(m)}$ 在继续观察 $n$ 步时，所记录的原 $\mathcal Q$ 标签恰好覆盖第 $0$ 步至第 $n+m-2$ 步，所以
$$
\bigvee_{j=0}^{n-1}T^{-j}\mathcal Q^{(m)}=\mathcal Q^{(n+m-1)}.
$$
除以 $n$ 取极限，得 $h(T,\mathcal Q^{(m)})=h(T,\mathcal Q)$。

接着，给定任一有限分割 $\mathcal P=\{P_1,\ldots,P_k\}$ 与很小的 $e_0>0$。$\mathcal Q^{(m)}$ 的有限原子并形成递增的一族代数，其并按假设生成 $\mathcal B$ 模零集。按第九章的测度逼近论证，可用这些代数里的事件 $E_i$ 逼近 $P_i$，使 $\sum_i\mu(P_i\triangle E_i)\le e_0$；由于标签数有限，可以取同一个 $m$ 使所有 $E_i$ 都由 $\mathcal Q^{(m)}$ 决定。如果在某点恰有一个 $E_i$ 命中，就输出该标签，否则任意输出一个确定标签。只要所有这些近似事件与原事件一致，输出就正确，所以误判概率不超过 $e_0$。由引理 10.2，
$$
h(T,\mathcal P)\le h(T,\mathcal Q^{(m)})+
 H(\mathcal P\mid\mathcal Q^{(m)}).
$$
随着所需的误判精度趋零，最后的条件熵由式（10.3）趋零；第一项又始终等于 $h(T,\mathcal Q)$。于是对任意 $\mathcal P$ 均有 $h(T,\mathcal P)\le h(T,\mathcal Q)$，而 $\mathcal Q$ 本身也是允许的分割，故上确界正是其熵率。

## 10.4 独立序列与旋转的名字复杂度

**推论 10.4（Bernoulli 左移的熵与旋转的熵）。** 有限 Bernoulli 信源的左移在乘积律下有 $h_\mu(T)=H(p)$。圆周旋转在 Lebesgue 律下的 Kolmogorov–Sinai 熵为零，无论旋转角是有理还是无理。

**证明。** 对左移，取 $\mathcal Q$ 记录第零位符号。它的前向原像记录所有坐标，故生成乘积 $\sigma$-代数；块名各符号独立，块熵正是 $nH(p)$。由定理 10.3 得熵值。

对圆周，先取由 $m$ 段半开圆弧组成的分割 $\mathcal Q$。各次原像只旋转原来的端点，观察 $n$ 步最多出现 $nm$ 个端点。因此去掉有限个零测端点后，共同细分至多有 $nm$ 个圆弧，块熵不超过 $\log_2(nm)$（用有限标签的最大熵界），每步熵趋零。对任一有限 Lebesgue 可测分割 $\mathcal P$，以有限圆弧并近似各个原子并取所有端点的共同细分；有限圆弧并能逼近 Lebesgue 可测集，因为其代数生成 Borel 集，完成化只再加入零测子集。按定理 10.3 证明中同样的标签预测方法，可令 $H(\mathcal P\mid\mathcal Q)$ 任意小，而 $h(T,\mathcal Q)=0$。式（10.2）给 $h(T,\mathcal P)=0$，故其上确界为零。对于无理旋转，这个结论不与遍历性矛盾：长期均匀访问位置，不等于系统每一步带来一个新的独立符号。

## 习题

[查看本章题解](SOLUTIONS.md#第十章)

<div data-mb-exercise="ch10-ex01">

**练习 10.1。** 若存在 $m\ge1$ 使 $T^m$ 几乎处处为恒等映射，证明 $h_\mu(T)=0$。证明不要求空间只有有限个点。

</div>

<div data-mb-exercise="ch10-ex02">

**练习 10.2。** 三元 Bernoulli 左移，三个符号概率分别为 $1/2,1/4,1/4$。求系统熵。若只记录“当前是否为第一种符号”，这份粗分割的熵率是多少？解释为何它不可能是前向生成分割。

</div>

<div data-mb-exercise="ch10-ex03">

**练习 10.3。** 对任意保测映射 $T$ 和正整数 $m$，证明 $h_\mu(T^m)=m h_\mu(T)$，允许熵为无穷。提示：分别比较每隔 $m$ 步取一次原分割、以及每隔 $m$ 步取一次连续 $m$ 步的联合分割。

</div>

<div data-mb-exercise="ch10-ex04">

**练习 10.4。** 在 $[0,1)$ 上令 $T(x)=2x\bmod1$，用 Lebesgue 概率，分割为 $[0,1/2)$ 和 $[1/2,1)$。证明它保测、这个二元分割前向生成，并计算 $h_\mu(T)$。

</div>

<div data-mb-exercise="ch10-ex05">

**练习 10.5。** 在有限 Bernoulli 左移中，令 $\mathcal Q$ 记录第零坐标，再令 $\mathcal P$ 一次记录从第零位到第 $m-1$ 位的完整窗口。求 $H(\mathcal P)$ 和 $h(T,\mathcal P)$，并与按 $T^m$ 转移后观察同一窗口的 $h(T^m,\mathcal P)$ 比较。为什么多看重复的坐标不会凭空增加每步新信息？

</div>
