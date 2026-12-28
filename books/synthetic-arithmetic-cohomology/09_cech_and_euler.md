# 第9章　有限 Čech 复形与长度 Euler 特征

仅在大的极点界知道截面，还不足以得知较小界的障碍。传统曲线通过 Čech 上同调度量无法拼合的局部数据；原稿中的算术截面也需要把精确限制组织成复形。

一个交区上的截面能否由两个局部截面之差写出，是一个余核问题。若每个局部截面都受同一极点界限制，把界放得很大所产生的新截面可能掩盖障碍。因此从局部数据组织成复形时，限制与改界的映射本身必须保留。

## 9.1 一个两开集模型

设一个对象空间具有两块 $U,V$，设 $\mathcal F(U),\mathcal F(V),\mathcal F(U\cap V)$ 属于阿贝尔范畴且有相容限制。两块 Čech 复形为

$$
C^0=\mathcal F(U)\oplus\mathcal F(V),\quad
C^1=\mathcal F(U\cap V),\quad d(a,b)=a|_{U\cap V}-b|_{U\cap V}.
$$

$H^0=\ker d$ 是一致的数据对；$H^1=\operatorname{coker}d$ 度量任意交区数据无法写成差的障碍。若这确实来自一个层，$H^0$ 是全局截面；要把 $H^1$ 识别为导出上同调，还需覆盖及系数的无环性条件。

取向量空间 $C^0=k^2\oplus k^2,C^1=k^3$，限制分别为 $(x,y)\mapsto(x,y,0)$、$(a,b)\mapsto(0,a,0)$。差映射的像张成头两个坐标，故 $\dim H^0=2,\dim H^1=1$。共有四个自由变量，却无法拼出第三个交区坐标。

## 9.2 长度 Euler 特征

**命题 9.1。** 对实值长度范畴的有限余链复形 $C^\bullet$，有
$\sum_j(-1)^j\ell(C^j)=\sum_j(-1)^j\ell(H^j(C))$。

**证明。** 令 $B^j=\operatorname{im}d^{j-1}$、$Z^j=\ker d^j$。两个短正合列给出 $\ell(C^j)=\ell(B^j)+\ell(H^j)+\ell(B^{j+1})$。有限交替求和时边界项两两抵消。证毕。

因此对短正合复形列，Euler 特征可加，也能用有限复形模型计算导出对象的 Euler 特征。不能把无穷交替和直接套用该式，除非另有收敛条件。

## 9.3 算术上的构造接口

外部原稿 I 的定义给每个有限非空轴集 $I$ 和 twist $D$ 一个复形 $R\Gamma_{\rm arith}(\mathfrak Z_I,D)$。$\mathfrak Z_I$ 表示图表和限制的数据系统，不假定它是普通的概形。原稿 I Lemma 11.9、Theorem 主 RR 的陈述要求有限图中的对象及增大极点界的箭头都能由长度范畴的有限复形同时实现（至自然拟同构）。只给每个 $D$ 选一个复形并证明 Euler 特征相同，并不满足同时相容这一要求。

$I$ 有 $n$ 个轴时只允许 $0,\ldots,n$ 次上同调。定义 $\chi(D)=\sum_j(-1)^j\ell H_{\rm arith}^j(D)$；各对象属于该长度范畴。下面两章将使用有限 Euler 特征运算推出具体公式的适用后果，并清楚区分原稿的存在性定理。

## 练习

<div data-mb-exercise="sac-09-01">

**练习 9.1。** 若 $\dim C^0=7,\dim C^1=5,\operatorname{rank}d=3$，求 $H^0,H^1$ 维数及 Euler 特征。

</div>

<div data-mb-exercise="sac-09-02">

**练习 9.2。** 三项复形 $k^2\xrightarrow{0}k^3\xrightarrow{\text{满}} k$，中间同调多少维？

</div>

<div data-mb-exercise="sac-09-03">

**练习 9.3。** 若两个局部数据的限制一致，为什么其构成 $H^0$？

</div>

<div data-mb-exercise="sac-09-04">

**练习 9.4。** 两个有限复形具有相同 Euler 特征能否推出拟同构？

</div>
