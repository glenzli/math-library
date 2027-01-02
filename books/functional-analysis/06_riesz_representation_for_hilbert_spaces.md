# 第六章　Hilbert 空间中的 Riesz 表示

在实平面上，线性泛函将向量 $(s,t)$ 映为标量 $2s-t$，这正是该向量与固定向量 $(2,-1)$ 的内积。该泛函在直线 $2s-t=0$ 上为零，其取值由输入向量在正交方向上的分量决定。本章研究何时可将给定泛函表示为与固定向量作内积。

在有限维空间可以按坐标求表示向量；但在无限维空间，形式上的坐标数列未必属于原空间。以下利用闭子空间投影定理证明：非零有界线性泛函的核具有一维正交补；在此基础上可以直接构造表示向量。

## 6.1 从零读数找到正交方向

设标量域 $\mathbb F$ 为 $\mathbb R$ 或 $\mathbb C$。第五章定义了实内积空间；在复向量空间中，复内积是满足共轭对称性 $\langle x,y\rangle=\overline{\langle y,x\rangle}$ 及正定性（$\langle x,x\rangle\ge0$，等号当且仅当 $x=0$）的二元型，本书约定它对第一变量线性、对第二变量共轭线性。复内积的实部在限制为实标量的空间上是第五章意义下的实内积，因此诱导范数满足范数公理。复 Hilbert 空间就是在这个范数下完备的复内积空间。统一地，实、复情形都有
$$
\langle ax,by\rangle=a\overline b\,\langle x,y\rangle,
\qquad \|x\|=\sqrt{\langle x,x\rangle}.
$$
在实数情形，共轭不改变标量。复空间上的线性泛函指复线性泛函。

按第三章的定义，$H^*$ 是全体有界线性泛函 $f:H\to\mathbb F$ 组成的对偶空间，范数为 $\|f\|=\sup_{\|x\|\le 1}|f(x)|$。用闭单位球而不是单位球面取上确界，在 $H=\{0\}$ 时也有意义。对非零的 $x$，把 $x/\|x\|$ 代入范数定义，就得到 $|f(x)|\le\|f\|\|x\|$；对 $x=0$，不等式也成立。

两个向量的泛函值相同，当且仅当它们的差属于 $f$ 的核。以下研究核的正交补。沿用第五章的记号，$M^\perp=\{z\in H:\langle z,m\rangle=0\text{ 对所有 }m\in M\}$。

第五章在实 Hilbert 空间中证明了投影定理。复空间可先按实空间处理：实内积 $(x,y)_{\mathbb R}=\operatorname{Re}\langle x,y\rangle$ 给出同一范数，因而仍完备；闭复线性子空间也是闭实线性子空间。实投影的余项 $z$ 对每个 $m\in M$ 和 $im\in M$ 都实正交。这分别给出 $\operatorname{Re}\langle z,m\rangle=0$ 及 $\operatorname{Im}\langle z,m\rangle=0$，故它也复正交。实投影的唯一性给出复分解的唯一性。复 Cauchy–Schwarz 也可从实情形得到：若 $\langle x,y\rangle\ne0$，选单位复数 $\eta$ 使 $\langle\eta x,y\rangle=|\langle x,y\rangle|$，对 $\eta x,y$ 用实不等式即可；零内积情形显然。

**命题 6.1（闭核与一维正交补）。** 设 $H$ 是 $\mathbb F$ 上的 Hilbert 空间，$f:H\to\mathbb F$ 是有界线性泛函。则 $M=\ker f=\{x\in H:f(x)=0\}$ 是闭线性子空间。若 $f=0$，则 $M=H$、$M^\perp=\{0\}$。若 $f\ne 0$，则 $M^\perp$ 是一维的；对其中任意单位向量 $e$，有 $f(e)\ne 0$，且每个 $x\in H$ 都有唯一分解
$$
x=m+\alpha e,\qquad m\in M,\quad \alpha=\langle x,e\rangle.
$$

**证明。** 线性保证 $M$ 是线性子空间。若 $m_j\in M$ 且 $m_j\to x$，则
$$
|f(x)|=|f(x-m_j)|\le \|f\|\|x-m_j\|\longrightarrow 0.
$$
所以 $x\in M$，即 $M$ 闭。又因为同时属于 $M$ 和 $M^\perp$ 的向量与自身正交，故 $M\cap M^\perp=\{0\}$。这也给出了 $f=0$ 时的结论。

设 $f\ne 0$，取 $x_0$ 使 $f(x_0)\ne 0$。第五章定理 5.8 给出实 Hilbert 空间中的闭子空间正交分解；本节上文已将该结论推广到复 Hilbert 空间。因 $H$ 完备且 $M$ 闭，可写 $x_0=m_0+z$，其中 $m_0\in M$、$z\in M^\perp$。于是 $f(z)=f(x_0)\ne 0$。取 $e=z/\|z\|$，便有 $f(e)\ne 0$。

任取 $w\in M^\perp$。向量 $w-\frac{f(w)}{f(e)}e$ 仍在 $M^\perp$ 中，同时它的读数为零，所以也在 $M$ 中。它只能是零向量。这说明 $M^\perp=\mathbb F e$；其中任何单位向量都不在 $M$ 中，故读数非零。再对任意 $x$ 使用投影定理，得到唯一分解 $x=m+\alpha e$。由于 $\langle m,e\rangle=0$ 且 $\langle e,e\rangle=1$，与 $e$ 作内积便得到 $\alpha=\langle x,e\rangle$。

## 6.2 表示向量及其长度

命题 6.1 表明，由 $f(e)$ 与 $x$ 在方向 $e$ 上的坐标即可确定 $f(x)$。实情形可直接将 $f(e)$ 作为 $e$ 的系数；复情形须依据内积第二变量的共轭线性选取系数。

**定理 6.2（Riesz 表示定理）。** 设 $H$ 是 $\mathbb F$ 上的 Hilbert 空间，内积对第一变量线性。对每个有界线性泛函 $f:H\to\mathbb F$，存在唯一向量 $y\in H$，使得
$$
f(x)=\langle x,y\rangle\qquad (x\in H).
$$
称 $y$ 为 $f$ 的表示向量，且 $\|f\|=\|y\|$。反过来，任意 $y\in H$ 都按上式定义一个有界线性泛函。若 $y\ne 0$，则 $y/\|y\|$ 是一个使 $|f(x)|$ 达到 $\|f\|$ 的单位向量。对应 $J:H\to H^*$，$J(y)(x)=\langle x,y\rangle$，是等距双射；它在实情形是线性的，在复情形是共轭线性的。

**证明。** 若 $f=0$，取 $y=0$。若 $f\ne 0$，按命题 6.1 取单位向量 $e\in(\ker f)^\perp$。对任意 $x$，其正交分解中属于核的分量在泛函作用下为零，因此
$$
f(x)=\langle x,e\rangle f(e)
    =\left\langle x,\overline{f(e)}\,e\right\rangle.
$$
因此表示向量为 $y=\overline{f(e)}\,e$。第二个等号使用了内积第二变量的共轭线性：将系数 $\overline{f(e)}$ 从第二变量提出时，得到 $f(e)$。

如果 $y$ 和 $z$ 都表示 $f$，那么对所有 $x\in H$ 都有 $\langle x,y-z\rangle=0$。取 $x=y-z$ 得 $\|y-z\|^2=0$，因此 $y=z$。

任给 $y\in H$，映射 $x\mapsto\langle x,y\rangle$ 对 $x$ 线性。第五章及第6.1节建立的实、复 Cauchy–Schwarz 不等式适用于内积空间中的任意两个向量，给出
$$
|\langle x,y\rangle|\le \|x\|\|y\|.
$$
故这个泛函有界，且其范数不超过 $\|y\|$。当 $y=0$ 时，两边都是零；当 $y\ne 0$ 时，取单位向量 $u=y/\|y\|$，有
$$
\langle u,y\rangle=\frac{\langle y,y\rangle}{\|y\|}=\|y\|.
$$
因此上界在所构造的单位向量处达到，故 $\|f\|=\|y\|$。这一论证不要求单位球紧致。

最后，表示的存在性和唯一性说明 $J$ 是双射。逐个代入 $x\in H$，由内积的第二变量规则得到
$$
J(ay+bz)=\overline a\,J(y)+\overline b\,J(z)
\qquad (a,b\in\mathbb F,\ y,z\in H).
$$
由范数等式，$\|J(y)-J(z)\|=\|J(y-z)\|=\|y-z\|$。复情形有 $J(iy)=-iJ(y)$，故若 $H\ne\{0\}$，则 $J$ 不是复线性映射。这不妨碍 $J(y)$ 为复线性泛函：两种线性分别涉及表示向量 $y$ 与输入向量 $x$。

## 6.3 两次验算：有限坐标与平方可和数列

**例题 6.3（复坐标中的表示向量）。** 在 $\mathbb C^2$ 中取内积 $\langle x,y\rangle=x_1\overline{y_1}+x_2\overline{y_2}$。求泛函 $f(x)=(1+i)x_1-2ix_2$ 的表示向量、范数和一个取到范数的单位向量。

**解。** 由于内积第二变量共轭线性，取 $y=(1-i,2i)$。代入内积，两个坐标的系数分别为 $1+i$ 和 $-2i$。由定理 6.2，$\|f\|=\|y\|=\sqrt{2+4}=\sqrt6$。对单位向量 $u=(1-i,2i)/\sqrt6$，直接计算得
$$
f(u)=\frac{(1+i)(1-i)-2i(2i)}{\sqrt6}
    =\frac{2+4}{\sqrt6}=\sqrt6.
$$
故该单位向量实现了泛函范数。

对于数列空间，按坐标取共轭只给出表示向量的候选；还须验证该数列属于原空间，且配对级数对每个输入收敛。以下使用标准 Hilbert 空间 $\ell^2(\mathbb F)$：由满足 $\sum_{n\ge 1}|x_n|^2<\infty$ 的数列组成，在内积 $\langle x,y\rangle=\sum_{n\ge 1}x_n\overline{y_n}$ 诱导的范数 $\|\cdot\|_2$ 下完备。

具体地，把复数列拆为实部和虚部，平方范数就是两个实平方可和数列的平方范数之和；由实 $\ell^2$ 的完备性得到复空间的完备性。配对定义良好，因为对 $|x_n|,|y_n|$ 的前 $N$ 项用实 Cauchy–Schwarz，得到 $\sum_{n=1}^N |x_n y_n|\le\|x\|_2\|y\|_2$，故配对绝对收敛。

**例题 6.4（几何级数给出的泛函）。** 在 $\ell^2(\mathbb C)$ 上，考虑
$$
f(x)=\sum_{n=1}^{\infty}a_n x_n,\qquad a_n=(i/2)^n.
$$
证明级数对每个 $x\in\ell^2(\mathbb C)$ 绝对收敛，并求表示向量、范数及一个取到范数的单位向量。

**解。** 对任意正整数 $N$，对两个由模组成的有限向量使用 Cauchy–Schwarz 不等式，得
$$
\sum_{n=1}^{N}|a_nx_n|
\le \left(\sum_{n=1}^{N}|a_n|^2\right)^{1/2}
     \left(\sum_{n=1}^{N}|x_n|^2\right)^{1/2}
\le \frac{\|x\|_2}{\sqrt3}.
$$
最后一步用了 $\sum_{n\ge 1}4^{-n}=1/3$。绝对值的部分和单调且有统一上界，故级数绝对收敛；有限和的线性传到极限，同时得到 $\|f\|\le 1/\sqrt3$。取 $y_n=\overline{a_n}=(-i/2)^n$，则 $\|y\|_2^2=1/3$，所以 $y$ 确在 $\ell^2(\mathbb C)$ 中，而逐项配对给出 $f(x)=\langle x,y\rangle$。取 $u=\sqrt3\,y$，则 $\|u\|_2=1$，并且
$$
f(u)=\sqrt3\sum_{n=1}^{\infty}a_n\overline{a_n}
    =\frac{1}{\sqrt3}.
$$
因此 $\|f\|=1/\sqrt3=\|y\|_2$。

## 6.4 少了完备性或内积会怎样

有界性保证核是闭子空间，这仅依赖范数估计。完备性用于投影定理，从而保证相应的正交分解存在。限制向量的取值范围后，即使沿用同一个内积公式，表示向量也可能不再存在。

**反例 6.5（不完备的内积空间）。** 令 $V=c_{00}(\mathbb C)$ 为只有有限个非零坐标的复数列所成的空间，取从 $\ell^2(\mathbb C)$ 继承的内积。$V$ 不完备，且例题 6.4 中 $f$ 的限制 $h=f|_V$ 有界线性，却不能由 $V$ 中的向量表示。

**证明。** 例题 6.4 中的 $y$ 的每个坐标都非零。将 $y$ 在第 $N$ 个坐标之后截为零，所得向量属于 $V$，并在 $\|\cdot\|_2$ 下收敛到 $y$，因为平方误差就是 $\sum_{n>N}|y_n|^2$。这些截断向量在 $V$ 中构成 Cauchy 列，却没有 $V$ 中的极限：若有，该极限在 $\ell^2$ 中也必须等于 $y$。

限制到 $V$ 不改变线性，也保留估计 $|h(x)|\le \|x\|_2/\sqrt3$。记 $e_n$ 为第 $n$ 个坐标是 $1$、其余坐标是 $0$ 的向量。若有 $v\in V$ 表示 $h$，对每个 $n$ 都有
$$
\overline{v_n}=\langle e_n,v\rangle=h(e_n)=(i/2)^n.
$$
这强迫 $v$ 的每个坐标都非零，与 $v\in V$ 矛盾。

反之，仅有 Banach 空间的完备性也不足以得到上述表示。对任意赋范空间上的非零有界线性泛函 $f$，可取 $z$ 使 $f(z)=1$，并将 $x$ 分解为 $(x-f(x)z)+f(x)z$，其中第一项属于核。这只是代数分解，既不保证两项正交，也未给出由原范数确定 $z$ 的方法。即使在完备空间上，泛函范数的上确界也未必能达到。

**反例 6.6（Banach 空间中的范数不取到）。** 取实 Banach 空间 $X=\ell^1(\mathbb R)$，即绝对可和的实数列配以范数 $\|x\|_1=\sum_{n\ge 1}|x_n|$；这里用到的是该数列空间在此范数下完备的标准事实。泛函
$$
g(x)=\sum_{n=1}^{\infty}\frac{n}{n+1}x_n
$$
有界线性，范数为 $1$，但在闭单位球上没有任何 $x$ 满足 $|g(x)|=1$。

**证明。** 系数的绝对值不超过 $1$，所以级数绝对收敛，极限保留线性，并且 $|g(x)|\le\|x\|_1$。另一方面，$\|e_n\|_1=1$，且 $g(e_n)=n/(n+1)\to 1$，故 $\|g\|=1$。若 $x\ne 0$ 且 $\|x\|_1\le 1$，则
$$
|g(x)|\le \sum_{n=1}^{\infty}\frac{n}{n+1}|x_n|
=\|x\|_1-\sum_{n=1}^{\infty}\frac{|x_n|}{n+1}<1.
$$
最后一个级数之和严格为正，因为至少一个坐标非零。当 $x=0$ 时，泛函值为零，同样不取等号。

若能用一个诱导原范数的内积把这个 $g$ 表示成与某个向量作内积，定理 6.2 中的单位向量检验就会使它取到范数，与反例矛盾。第四章的实 Hahn–Banach 定理保证的是另一件事：实赋范空间的线性子空间上的有界线性泛函，可以等范地延拓到整个空间。延拓回答的是怎样扩大定义域；Riesz 表示回答的是在给定的 Hilbert 空间中，哪一个向量产生这个泛函。一般 Banach 空间的对偶仍由有界线性泛函组成，却不能仅凭完备性就把它认作原空间中的表示向量。

## 6.5　强制性怎样保证变分方程可解

设 $u$ 为未知向量。对每个测试向量 $v$，要求双变量形式的取值 $a(u,v)$ 等于给定的泛函值 $\ell(v)$。Riesz 表示将这一组标量等式转化为关于 $u$ 的算子方程；以下证明，在给定形式有界的前提下，在 $v=u$ 时的统一下界足以保证该算子为满射。

**定理 6.7（Lax–Milgram）。** 设 $H$ 是 $\mathbb F$ 上的 Hilbert 空间，内积对第一变量线性。令 $a:H\times H\to\mathbb F$ 对第一变量线性、对第二变量共轭线性（在实情形为双线性）。设有有限常数 $M\ge0$、$\alpha>0$，使
$$
|a(u,v)|\le M\|u\|\|v\|\quad(u,v\in H),\qquad
\operatorname{Re}a(v,v)\ge\alpha\|v\|^2\quad(v\in H).
$$
第二个条件称为强制性。对每个有界共轭线性泛函 $\ell:H\to\mathbb F$，存在唯一 $u\in H$，满足
$$
a(u,v)=\ell(v)\quad(v\in H),\qquad
\|u\|\le \alpha^{-1}\|\ell\|,
\quad \|\ell\|=\sup_{\|v\|\le1}|\ell(v)|.
$$

**证明。** $v\mapsto\overline{\ell(v)}$ 是有界线性泛函。对它用定理 6.2 再取共轭，得唯一 $f\in H$ 使 $\ell(v)=\langle f,v\rangle$，且 $\|f\|=\|\ell\|$。同样，对每个 $u$ 固定后表示 $a(u,\cdot)$，得到 $Au\in H$ 使 $a(u,v)=\langle Au,v\rangle$。表示向量的唯一性和 $a$ 的第一变量线性保证 $A:H\to H$ 线性。Riesz 的范数等式给 $\|Au\|\le M\|u\|$。变分方程于是等价于 $Au=f$。

强制性和 Cauchy–Schwarz 不等式给出
$$
\alpha\|u\|^2\le\operatorname{Re}\langle Au,u\rangle\le\|Au\|\|u\|.
$$
对 $u\ne0$ 除以 $\|u\|$，得到 $\|Au\|\ge\alpha\|u\|$，而 $u=0$ 时该式也成立。这说明 $A$ 单射。若 $Au_n$ 在 $H$ 中收敛，对 $u_n-u_m$ 使用下界，知 $(u_n)$ 是 Cauchy 列，故收敛到某个 $u\in H$。由 $A$ 有界，$Au_n\to Au$，值域因此闭。

若 $w$ 属于值域的正交补，则 $\langle Au,w\rangle=0$ 对每个 $u$ 成立。特别取 $u=w$，由强制性得 $\alpha\|w\|^2\le0$，故 $w=0$。闭值域的正交补为零，由第 6.1 节说明的实、复闭子空间正交分解可知，值域就是 $H$。于是 $Au=f$ 有唯一解，由前述下界得 $\|u\|\le\|f\|/\alpha$。此证明包括零空间，此时解和右端均为零。

**例题 6.8（系数带虚部的变分方程）。** 在 $\ell^2(\mathbb C)$ 上取
$$
a(u,v)=\sum_{n\ge1}\left(1+\frac{i}{n}\right)u_n\overline{v_n},
\qquad \ell(v)=\langle f,v\rangle,
\quad f\in\ell^2(\mathbb C).
$$
求方程的解，并判断定理中的稳定估计常数能否对全部 $f$ 统一减小。

**解。** 系数的模不超过 $\sqrt2$，由 Cauchy–Schwarz 知级数绝对收敛且 $M=\sqrt2$ 可用。取 $v=u$，其实部是 $\|u\|^2$，故可取 $\alpha=1$。对第 $n$ 个单位坐标向量测试，得 $u_n=f_n/(1+i/n)$。因每个分母的模至少是一，$u$ 属于 $\ell^2$，代入公式可验证所有测试等式。取 $f=e_n$ 时，$\|u\|/\|f\|=1/\sqrt{1+1/n^2}$ 趋于一，所以稳定常数 $1$ 不能统一改小。

逐点的正性比定理所用的强制性弱。把上例的系数改成 $4^{-n}$，对每个非零 $u$ 都有 $a(u,u)>0$，但在 $u=e_n$ 上没有统一的正下界。取 $f_n=2^{-n}$，右端仍由 $\ell^2$ 中的向量给出，每个坐标方程却强迫 $u_n=2^n$，所以无解。[第八十二章](82_hilbert_infsup_and_mixed_constraint_systems.md)将值域闭性和测试方向的条件分别写出，再把强制性用到约束空间。

## 习题

[查看本章题解](SOLUTIONS.md#第六章)

<div data-mb-exercise="ch06-ex01">

**练习 6.1**　在带标准内积的 $\mathbb C^2$ 中取 $v=(1,i)$。令 $F(x)=\langle x,v\rangle$，$G(x)=\langle v,x\rangle$。判断哪个属于复对偶，求它的表示向量与范数，并找出所有使它的模达到范数的单位向量。

</div>

<div data-mb-exercise="ch06-ex02">

**练习 6.2**　设 $H$ 是实或复 Hilbert 空间，$f\in H^*$ 非零，$y$ 是它的表示向量。用 $f(x)$ 和 $y$ 写出任意 $x\in H$ 在 $\ker f$ 上的投影，进而求 $x$ 到 $\ker f$ 的距离。求满足 $f(x)=1$ 的唯一最小范数向量及其范数。

</div>

<div data-mb-exercise="ch06-ex03">

**练习 6.3**　给定任意标量数列 $(a_n)_{n\ge 1}$，在 $c_{00}(\mathbb F)$ 上定义 $L_0(x)=\sum_{n\ge 1}a_nx_n$，此处实际只对有限项求和。证明 $L_0$ 能延拓为 $\ell^2(\mathbb F)$ 上的有界线性泛函，当且仅当 $\sum_{n\ge 1}|a_n|^2<\infty$；若能，求唯一的有界线性延拓及其范数。

</div>

<div data-mb-exercise="ch06-ex04">

**练习 6.4**　设 $H$ 是实或复 Hilbert 空间，$M$ 是其闭线性子空间，$g:M\to\mathbb F$ 在继承的范数下有界且线性。刻画 $g$ 在 $H$ 上的所有有界线性延拓的表示向量。证明恰有一个延拓的范数等于 $\|g\|$，并用投影 $P_M$ 写出这个延拓。

</div>

<div data-mb-exercise="ch06-ex05">

**练习 6.5**　取反例 6.5 中的 $V$ 和 $h$，令 $M=\ker h$。证明 $M$ 是 $V$ 的闭真子空间，但在 $V$ 中取正交补时有 $M^\perp=\{0\}$。进一步证明：对每个 $x\in V\setminus M$，都不存在使 $\|x-m\|_2$ 最小的 $m\in M$。

</div>

<div data-mb-exercise="ch06-ex06">

**练习 6.6**　在配备标准内积（对第一变量线性）的 $H=\mathbb C^2$ 上，令 $A(u_1,u_2)=(2u_1+(1+i)u_2,\ 2u_2)$、$a(u,v)=\langle Au,v\rangle$，右端取 $\ell(v)=(3+i)\overline{v_1}+2\overline{v_2}$。求满足定理 6.7 的最佳强制性常数，解出 $u$，并核对定理给出的范数估计。

</div>

<div data-mb-exercise="ch06-ex07">

**练习 6.7**　设 $a_0$ 如定理 6.7，强制性常数为 $\alpha>0$。同类型的型 $c$ 满足 $|c(u,v)|\le\delta\|u\|\|v\|$，其中 $0\le\delta<\alpha$。记 $u_0,u$ 分别为 $a_0$ 与 $a_0+c$ 在同一右端下的解。证明两解都存在，且 $\|u-u_0\|\le \delta\|u_0\|/(\alpha-\delta)$。若放宽到 $\delta=\alpha$，举出一个新方程无解的例子。

</div>
