# 第16章　Kummer 条件、Selmer 群与有限秩证书

BSD 的代数侧不是单独的 Mordell–Weil 群，而是全局类及在每个处可由点实现的局部条件。有限层 Selmer 群恰好把这两层信息放在一个核中。

障碍往往出现在某个局部场中的一阶上同调：一个类可能并非零，却确实由一个局部点给出。把这些允许的类编码为改变系数后的核，才使不同地方的局部条件能够通过同一个全局箭头表达出来。

## 16.1 由表示扩张编码局部条件

设 $M$ 为有限 $G$ 模，$e>0$ 杀掉 $M$。给出连续一 cocycles $z_1,\ldots,z_d$，令 $T=(\mathbb Z/e)^d$ 取平凡作用，定义 $E=M\oplus T$ 上的作用为

$$
\sigma(m,t)=(\sigma m+\sum_i t_i z_i(\sigma),t).
$$

代表元改变 $e$ 的倍数不影响和值。由 cocycle 等式
$z_i(\sigma\tau)=z_i(\sigma)+\sigma z_i(\tau)$ 验证这确为群作用。于是 $0\to M\to E\to T\to0$ 是短正合模列。长正合列中连接映射送第 $i$ 个标准基到 $[z_i]$，故若它们生成 $U\subset H^1(G,M)$，

$$
U=\ker(H^1(G,M)\to H^1(G,E)).
$$

这给出把任意有限局部子群条件改写成映射后消失的方式，而不需选取坐标中的判据。

## 16.2 Kummer 群与秩证书

令 $A/k$ 为阿贝尔簇，$M=A[p^m]$（数域特征零），局部条件 $U_w$ 为 $A(k_w)/p^m A(k_w)$ 的 Kummer 像。由乘 $p^m$ 的正合列（在代数闭包点上为满）推出全局短正合列
$0\to A(k)/p^m A(k)\to\operatorname{Sel}_{p^m}(A/k)\to\operatorname{Sha}(A/k)[p^m]\to0$，最后一项为处处局部平凡类。

上节构造的 $E_w$ 使局部测试成为 $H^1(k_w,M)\to H^1(k_w,E_w)$ 后消失。原稿 II 的两轴比较及 exact $W_D$ 将 Selmer 群同构到算术截面端的核；长度记录其阶。这是外部输入（原稿 II 的 Selmer comparison corollary）。

**命题 16.1。** 设 $\Lambda\subseteq A(k)$ 为有限生成给定点的子群，$Q_m$ 为 Selmer 群除去这些点的 Kummer 像。若 $A(k)$ 有限生成，且 $\operatorname{Sha}(A/k)[p^m]$ 有限，则
$\log|Q_{m+1}|-\log|Q_m|\ge(\operatorname{rank}A(k)-\operatorname{rank}\Lambda)\log p$。

**证明。** 先商点的 Kummer 像，短正合列左端成为
$A(k)/(\Lambda+p^mA(k))\simeq (A(k)/\Lambda)/p^m(A(k)/\Lambda)$。记 $G_0=A(k)/\Lambda$，其自由秩 $d_0$，有限挠部分 $T_0$。左端的阶为 $p^{md_0}|T_0/p^mT_0|$，随着 $m$ 增加，挠商阶与 $\operatorname{Sha}[p^m]$ 的阶均不减，取两层对数差得结论。证毕。

故若两层精确长度相等，则 $d_0=0$，给定点在有理化后张成。有限次严格增加不证明未张成，因为挠部分尚可能未饱和。在原稿 Finiteness 的全体 $\operatorname{Sha}$ 有限性结论及 Mordell–Weil 有限生成性作为输入时，已张成的列表最终会达到长度稳定。

## 练习

<div data-mb-exercise="sac-16-01">

**练习 16.1。** 若某点的局部 Kummer 类为零，作为 $H^1(G,E)$ 像是否必为零？

</div>

<div data-mb-exercise="sac-16-02">

**练习 16.2。** 若 $A(k)/\Lambda\simeq\mathbb Z^2\oplus\mathbb Z/9$，取 $p=3$，求两层点商 $m=1,2$ 的阶。

</div>

<div data-mb-exercise="sac-16-03">

**练习 16.3。** 某两层 $\log|Q_m|$ 与 $\log|Q_{m+1}|$ 完全相等，说明何种张成而非何种张成。

</div>

<div data-mb-exercise="sac-16-04">

**练习 16.4。** 设自由秩差为零，$\operatorname{Sha}$ 有限，解释为何长度终将稳定。

</div>
