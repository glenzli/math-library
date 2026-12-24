# 第二十八章　吹起一条曲线后，例外除子在哪一幂才留下贡献

吹起射影平面的一点时，最醒目的计算是例外曲线的自交数为负一。换成三维空间里的一条直线，例外除子自己推回去却为零，它的平方才看见这条直线，而三次幂又要看法丛是否扭曲。这里把同一个计算分成两步：先在例外除子上数法方向，再沿射影纤维将它们的交叉推回中心。

## 28.1　例外除子纤维记录法线

在代数闭域上取光滑整簇 $X$ 及非空光滑闭子簇 $i:Z\hookrightarrow X$，余维为 $c\ge1$。记 $\pi:\widetilde X=\operatorname{Bl}_Z X\to X$，$E$ 为由 $\mathcal I_Z\mathcal O_{\widetilde X}$ 定义的 Cartier 除子，$j:E\hookrightarrow\widetilde X$。吹起外面保持原样，中心处的纤维是法丛 $N=N_{Z/X}$ 的射影化。我们约定 $\mathbb P(N)$ 参数化一维**子空间**，故有
$$
E=\mathbb P(N),\qquad p:E\to Z,\qquad \pi j=ip,\qquad
\mathcal O_{\widetilde X}(E)|_E=\mathcal O_E(-1).
\tag{28.1}
$$

可从 Rees 代数核对符号。吹起是 $\operatorname{Proj}\bigoplus_{a\ge0}\mathcal I_Z^a$；模掉 $\mathcal I_Z$ 后得到例外除子的分次代数 $\bigoplus_{a\ge0}\mathcal I_Z^a/\mathcal I_Z^{a+1}=\operatorname{Sym}(\mathcal I_Z/\mathcal I_Z^2)$。在光滑中心处，这个等式可沿着局部 étale 坐标检验：选 $c$ 个方程作法方向的坐标，再添上沿中心的坐标，微分成为一组基；在相应的坐标子空间中，关联分次的第 $a$ 项恰由法方向变量的 $a$ 次单项式生成，无其他关系。平坦基变换保留这些分次项，故局部等式粘合。Rees 的正一次线丛正是 $\mathcal I_Z\mathcal O_{\widetilde X}=\mathcal O_{\widetilde X}(-E)$：在一个吹起图内，它由所选的法方向方程生成，图与图之间的比值就是射影坐标的比值。限制到 $E$ 后这给 $\mathcal O_E(1)$，取反即为式 (28.1)。

## 28.2　在纤维上推幂，产生逆 Chern 类

在 Chow 群中运算，使用 Cartier 除子截取、适当推前及投影公式。令 $\xi=c_1(\mathcal O_E(1))$。相对射影空间的维数为 $c-1$，故
$$
p_*(\xi^a\cap[E])=0\ (a<c-1),\qquad
p_*(\xi^{c-1}\cap[E])=[Z].
$$
第一项的循环维数超过底空间维数，适当推前只能为零；第二项在每条一般纤维上是 $c-1$ 个超平面的交，次数为一。

从射影丛上的正合列
$$
0\longrightarrow\mathcal O_E(-1)\longrightarrow p^*N\longrightarrow Q\longrightarrow0
$$
看 $c(Q)=p^*c(N)/(1-\xi)$ 的 $c$ 次项。因 $Q$ 的秩为 $c-1$，该项为零，于是
$$
\xi^c+p^*c_1(N)\xi^{c-1}+\cdots+p^*c_c(N)=0.
\tag{28.2}
$$
这里所有符号为正，来自参数化直线而不是商线的约定。将式 (28.2) 乘相应的幂，再按投影公式推到 $Z$，可见 $p_*(\xi^{c-1+r}\cap[E])$ 由旧项作递推，初项为 $[Z]$。定义 Segre 类 $s_0(N)=1$，对 $r>0$ 令
$$
s_r(N)=-\sum_{a=1}^{\min(c,r)}c_a(N)s_{r-a}(N),
$$
则归纳给 $p_*(\xi^{c-1+r}\cap[E])=s_r(N)\cap[Z]$。也就是说 $1+s_1+s_2+\cdots$ 是 Chern 总类 $c(N)$ 在分次意义下的逆，前两项为 $-c_1$ 和 $c_1^2-c_2$。

## 28.3　例外除子的幂怎样推回去

**定理 28.1（例外幂推前）。** 在上述约定下，对 $k\ge1$ 有
$$
\pi_*(E^k\cap[\widetilde X])=
\begin{cases}
0,&1\le k<c,\\
(-1)^{k-1}i_*(s_{k-c}(N)\cap[Z]),&k\ge c.
\end{cases}
\tag{28.3}
$$

**证明。** 一次与 $E$ 相交得到 $j_*[E]$。其余 $k-1$ 次只需把 $E$ 的线丛限制到 $E$ 上，按式 (28.1) 其第一 Chern 类为 $-\xi$，所以
$$
E^k\cap[\widetilde X]=j_*\big((-\xi)^{k-1}\cap[E]\big).
$$
再用 $\pi j=ip$ 及前节算出的 $p_*$，即得两行。$\square$

尤其第一项不为零的一般候选是第 $c$ 幂，它只看基中心的循环类；下一幂才出现法丛的第一 Chern 类。若某个类在底空间 $X$ 上定义，可先把它与式 (28.3) 的右侧相交再取次数，不必在吹起空间上为每个乘积另找代表。内部的 $s_r(N)\cap[Z]$ 与外部的 $i_*$ 不应混写：前者在 $Z$ 的 Chow 群中，后者才把支持移回 $X$。

## 28.4　算一次沿射影三维空间直线的吹起

取 $X=\mathbb P^3$，$Z=L$ 是一条直线，令 $H$ 是拉回的超平面类。直线由两个独立线性方程切出，所以 $N=\mathcal O_L(1)\oplus\mathcal O_L(1)$。由定理，$H^2E$ 的次数为零，$HE^2$ 为 $-\deg L=-1$，而 $E^3$ 为 $-\deg c_1(N)=-2$。另有 $H^3=1$，故
$$
\int_{\widetilde X}(H-E)^3=1+3(-1)-(-2)=0.
$$
这还有一个直接的几何核对：经过直线 $L$ 的平面组成一个铅笔，吹起后变成到 $\mathbb P^1$ 的映射，$H-E$ 是目标超平面类的拉回，其平方早已为零。若误把 $E|_E$ 写成 $\xi$，上面的数字便不再吻合。

关于正则嵌入的 Segre 类和例外除子的推前，可参见 [Paolo Aluffi, *Segre classes and applications*, §2](https://www.math.fsu.edu/~aluffi/papers/2021Scaiosv.pdf#page=6)。非光滑中心仍可通过射影法锥定义 Segre 类，但不能把它径直换成本章的向量丛逆 Chern 类。

## 习题

[查看本章题解](SOLUTIONS.md#第二十八章)

<div data-mb-exercise="ch28-ex01">

**练习 28.1。** 吹起 $\mathbb P^3$ 中一个点。求 $H^2E,HE^2,E^3$ 的次数，并从几何上核对 $(H-E)^3$ 的次数。

</div>

<div data-mb-exercise="ch28-ex02">

**练习 28.2。** 吹起 $\mathbb P^4$ 中一条直线。求 $HE^3,E^4$ 的次数，验证 $(H-E)^4$ 的次数为零。

</div>

<div data-mb-exercise="ch28-ex03">

**练习 28.3。** 设 $Z\subset\mathbb P^3$ 是一条光滑平面二次曲线。求其法丛的写法和 $\deg c_1(N)$，再算 $HE^2,E^3$ 与 $(2H-E)^3$ 的次数。

</div>

<div data-mb-exercise="ch28-ex04">

**练习 28.4。** 若中心是一个光滑 Cartier 除子 $Z$，吹起是恒等。用式 (28.3) 证明其例外幂的推前恰好仍是通常的 $Z^k$，并解释为什么两组符号会抵消。

</div>

<div data-mb-exercise="ch28-ex05">

**练习 28.5。** 吹起 $\mathbb P^4$ 中一个线性平面。求 $H^2E^2,HE^3,E^4$ 的次数；最后一项要走到第二 Segre 类。再与从平面向外投影的铅笔作一次核对。

</div>
