# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 题解。** 两类过程的强度分别为 $8(1/4)=2$ 和 $8(3/4)=6$。区间 $I$ 长 $1/2$，区间 $J$ 长 $1$，且两者不交。由定理 1.6，$X(I),Y(I),X(J),Y(J)$ 相互独立，泊松参数依次为 $1,3,2,6$。因此所求概率为
$$
\left(e^{-1}\frac{1^1}{1!}\right)e^{-3}e^{-2}
\left(e^{-6}\frac{6^2}{2!}\right)=18e^{-12}.
$$

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 题解。** 由命题 1.4，$X(I)\sim\operatorname{Pois}(p\mu)$，$Y(I)\sim\operatorname{Pois}(q\mu)$，两者独立。因 $q\mu>0$，事件 $Y(I)=b$ 对每个非负整数 $b$ 都有正概率。给定该事件后，$X(I)$ 的分布不变，而 $N(I)=X(I)+b$，故
$$
\Pr(N(I)=n\mid Y(I)=b)=
\begin{cases}
0,&0\le n<b,\\[2mm]
\displaystyle e^{-p\mu}\frac{(p\mu)^{n-b}}{(n-b)!},&n\ge b.
\end{cases}
$$

给定 $N(I)=0$ 时，两类计数都恒为零，因而独立。给定 $N(I)=n\ge1$ 时，由引理 1.3，
$$
\Pr(X(I)=0\mid N(I)=n)=q^n,\qquad
\Pr(Y(I)=0\mid N(I)=n)=p^n.
$$
两者均为正，但在此条件下两类不可能同时为零，因为它们的和为 $n$。所以当 $n\ge1$ 时不独立。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 题解。** $X(I)$ 与 $Y(J)$ 独立。它们是不同类别过程的增量，各只依赖本类过程在两个端点的值；定理 1.6 的过程独立不要求这两个观察区间不交。

令 $\rho=p\lambda$。$X(I)=X(J)=0$ 当且仅当 $I\cup J=(0,3]$ 内没有 $A$ 类点。由定理 1.6，此事件概率为 $e^{-3\rho}$。另一方面，两段各长 $2$，所以
$$
\Pr(X(I)=0)\Pr(X(J)=0)=e^{-2\rho}e^{-2\rho}=e^{-4\rho}.
$$
当 $\rho>0$ 时，两式不等，两个同类计数不独立。当 $\rho=0$ 时，两个计数都恒为零，故独立。因此同类计数独立当且仅当 $p\lambda=0$。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 题解。** 令 $C$ 表示抽签结果，$C=1$ 表示全标为 $A$，且 $\Pr(C=1)=p$。每个点单独被标为 $A$ 的概率确是 $p$。但在已知一段内至少有两个点时，前两个点都标为 $A$ 的条件概率是 $p$ 而不是 $p^2$：它们使用的是同一个 $C$。因此不满足定义 1.2 的标记独立性。

取正长度区间 $I$，令 $\mu=\lambda|I|>0$。有 $X(I)=CN(I)$，且 $C$ 与 $N(I)$ 独立，所以 $X(I)$ 的均值为 $p\mu$。如果它服从泊松分布，参数只能是 $p\mu$。然而
$$
\Pr(X(I)=0)=1-p+p e^{-\mu}>e^{-p\mu}.
$$
这个严格不等式来自 $x\mapsto e^{-x}$ 的严格凸性：$0$ 与 $\mu$ 不同，且权重 $1-p,p$ 都为正。右边才是 $\operatorname{Pois}(p\mu)$ 的零计数概率，故 $X(I)$ 不服从泊松分布。

最后，$\Pr(X(I)>0)=p(1-e^{-\mu})>0$，$\Pr(Y(I)>0)=(1-p)(1-e^{-\mu})>0$。但两类计数不可能同时为正，因为一次抽签把所有点送往同一类。所以它们不独立。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 题解。** 记 $I_1=(0,1]$、$I_2=(1,2]$，两段门槛分别为 $p_1=1/3$、$p_2=2/3$。给定两段原计数 $n_1,n_2$，第一段使用前 $n_1$ 个均匀变量，第二段使用紧接着的 $n_2$ 个。两个编号块不交，且均匀变量列独立于原计数。因而可以按引理 1.3 的选位置方法在各段分别计算，只是两段用的参数不同。再乘上两段总数的联合概率，由定义 1.1 的独立增量，对任意非负整数 $a_j,b_j$ 得
$$
\begin{aligned}
&\Pr(X(I_1)=a_1,\ Y(I_1)=b_1,\ X(I_2)=a_2,\ Y(I_2)=b_2)\\
&\quad=\prod_{j=1}^2
   \left[\pi_\lambda(a_j+b_j)\binom{a_j+b_j}{a_j}
          p_j^{a_j}(1-p_j)^{b_j}\right]\\
&\quad=\prod_{j=1}^2 \pi_{\lambda p_j}(a_j)\,\pi_{\lambda(1-p_j)}(b_j).
\end{aligned}
$$
最后一步是在每一段分别做命题 1.4 的阶乘化简。四个计数因此相互独立。$X(K)=X(I_1)+X(I_2)$ 和 $Y(K)=Y(I_1)+Y(I_2)$ 是对互不重叠的两组计数分别求和，故也独立。

若两个独立泊松变量的参数是 $u,v$，则它们的和在非负整数 $k$ 处的概率由二项式定理给出：
$$
\sum_{i=0}^k e^{-(u+v)}\frac{u^i v^{k-i}}{i!(k-i)!}
=e^{-(u+v)}\frac{(u+v)^k}{k!}.
$$
这里 $p_1+p_2=1$，且 $(1-p_1)+(1-p_2)=1$，所以两类合计数的参数都是 $\lambda$。其联合概率为 $\pi_\lambda(a)\pi_\lambda(b)$。

由定义 1.1，$N(K)\sim\operatorname{Pois}(2\lambda)$，且 $\lambda>0$，故每个非负整数 $n$ 都可以用作条件。又因为 $X(K)+Y(K)=N(K)$，对 $0\le k\le n$，
$$
\Pr(X(K)=k\mid N(K)=n)
=\frac{\pi_\lambda(k)\pi_\lambda(n-k)}{\pi_{2\lambda}(n)}
=\binom nk\,2^{-n}.
$$
其余取值的概率为零。这是给定合并总数后的二项分布，参数为 $n,1/2$，并不是固定每段总数之后的分布。若真的把 $I_1$ 的门槛改成 $1/2$，由命题 1.4，该段 $A$ 类计数将服从 $\operatorname{Pois}(\lambda/2)$，而反例 1.7 中它服从 $\operatorname{Pois}(\lambda/3)$。所以不能这样替换。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 解。** 有记录就是事件 $\{R_1\le L\}$，由命题 2.3，其概率 $1-e^{-\lambda\pi L^2}$ 为正。对 $0\le r\le L$，事件 $\{R_1\le r\}$ 包含在有记录事件中，所以
$$
\Pr(R_1\le r\mid R_1\le L)
=\frac{1-e^{-\lambda\pi r^2}}{1-e^{-\lambda\pi L^2}}.
$$
在 $r<0$ 时分布函数为零，在 $r>L$ 时为一。

对 $0<r\le L$，由 $\lim_{x\to0}(1-e^{-x})/x=1$，上式趋于 $r^2/L^2$；在 $r=0$ 时也得到零。极限是圆盘中一个按面积均匀的点到圆心的距离分布，这也与命题 2.7 取 $n=k=1$ 一致。它不是强度为零时的条件分布：按命题 2.3，那时没有记录，不能用一个概率为零的有记录事件作上述条件化。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 解。** 令 $h=|D_1\cap D_2|$。两个圆盘都空，恰好等价于它们的并集为空。并集是有界 Borel 集，面积为 $2\pi r^2-h$，故由定义 2.1，
$$
\Pr(E_1\cap E_2)=e^{-\lambda(2\pi r^2-h)}.
$$
每个圆盘单独为空的概率都是 $e^{-\lambda\pi r^2}>0$。因此
$$
\Pr(E_2\mid E_1)=e^{-\lambda(\pi r^2-h)}.
$$
这等于未加条件时的 $\Pr(E_2)$ 当且仅当 $h=0$，所以这也正是两事件独立的条件。

若 $d<2r$，两站中点周围半径为 $r-d/2$ 的圆盘由三角不等式包含在交集中，故 $h>0$。若 $d>2r$，两盘不交；若 $d=2r$，它们只在中点相切，交集面积仍为零。因此独立当且仅当 $d\ge 2r$。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 解。** 将大盘分成 $D(o,a)$、$D(o,b)\setminus D(o,a)$ 和 $D(o,L)\setminus D(o,b)$ 三块。由 $a^2=L^2/3$ 和 $b^2=2L^2/3$，三块面积各占大盘的 $1/3$。按命题 2.6，给定总数是四，每个随机编号点独立地以概率 $1/3$ 落入各块。

由式 (2.1)，$R_1>a$ 要求第一块没有点，$R_3\le b$ 要求前两块合计至少三个点。因此第二、三块的点数只能分别为 $(3,1)$ 或 $(4,0)$。两种情况互斥，所求概率为
$$
\binom 43\left(\frac13\right)^3\frac13
+\left(\frac13\right)^4
=\frac{5}{81}.
$$

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 解。** 当 $0\le r<L$，小盘至多有 $n<k$ 个点，由式 (2.1)，条件尾概率为一。对 $r\ge L$，令
$$
A=D(o,r)\setminus D(o,L),\qquad
\mu=\lambda\pi(r^2-L^2).
$$
$A$ 与内盘不相交，因而由定义 2.1，$N(A)$ 独立于内盘计数，并服从 $\operatorname{Pois}(\mu)$。给定内盘有 $n$ 个点后，$R_k>r$ 等价于 $N(A)\le k-n-1$，于是
$$
\Pr(R_k>r\mid N(D(o,L))=n)
=e^{-\mu}\sum_{j=0}^{k-n-1}\frac{\mu^j}{j!},\qquad r\ge L.
$$
$r=L$ 时外环为空，公式给出一。

当 $k=n+1$ 时，和式只剩 $j=0$ 一项。对每个 $s\ge 0$，取 $r=\sqrt{L^2+s/\pi}$，得到
$$
\Pr\bigl(\pi(R_{n+1}^2-L^2)>s\mid N(D(o,L))=n\bigr)=e^{-\lambda s}.
$$
因此面积增量的条件分布是率为 $\lambda$ 的指数分布。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 解。** 记 $Q=R_1^2/R_2^2$。由命题 2.9，分子、分母几乎必然为正且有限。固定 $b>0$ 和 $0\le q\le 1$，令 $M=N(D(o,b))$。按式 (2.1)，$R_2\le b$ 恰好等价于 $M\ge 2$。

给定 $M=n\ge 2$，按命题 2.6 随机编号。各点的标准化平方半径
$$
V_i=\frac{\|X_i-o\|^2}{b^2},\qquad 1\le i\le n,
$$
相互独立，且由面积比例公式在 $[0,1]$ 上均匀。它们几乎必然不并列，而 $Q$ 是最小值除以第二小值。先指定不同的编号 $i,j$ 分别占据这两个名次。若第二小值 $V_j$ 落在 $v$ 处，要使 $Q\le q$，就要 $V_i\le qv$，其余 $n-2$ 个值都大于 $v$。利用独立的均匀密度对 $v$ 积分，这个指定名次且满足比值条件的概率是
$$
\int_0^1 qv(1-v)^{n-2}\,dv.
$$
对 $n(n-1)$ 个互斥的有序编号对求和。所得概率是取 $q=1$ 时的 $q$ 倍，而取 $q=1$ 时事件必然发生。因此 $\Pr(Q\le q\mid M=n)=q$。

现在对 $n\ge 2$ 求全概率，得到
$$
\Pr(Q\le q,\ R_2\le b)
=\sum_{n=2}^\infty q\,\Pr(M=n)
=q\,\Pr(R_2\le b).
$$
令 $b$ 趋于无穷，由 $R_2$ 几乎必然有限可得 $\Pr(Q\le q)=q$。这给出均匀分布；上面的联合概率也正是两个边缘概率的乘积。范围以外的阈值由 $0\le Q\le 1$ 和 $R_2>0$ 直接处理，所以联合分布函数处处因子化，$Q$ 与 $R_2$ 独立。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 解答。** 令 $U=N(A\setminus B)$、$V=N(A\cap B)$、$W=N(B\setminus A)$。这三个区域两两不交，面积都为 $1$，故按定义 3.1，$U,V,W$ 是相互独立的 $\operatorname{Pois}(\lambda)$ 随机变量。原来的读数是
$$
2(U+V)-(V+W)=2U+V-W.
$$
由命题 3.3，均值为 $(2+1-1)\lambda=2\lambda$，方差为 $(2^2+1^2+(-1)^2)\lambda=6\lambda$。

另一方面，$\operatorname{Cov}(N(A),N(B))=\operatorname{Cov}(U+V,V+W)$。将协方差展开，不同计数间的项因独立性为零，只留下 $\operatorname{Var}(V)=\lambda$。这项正协方差正是两扇窗共享的点所贡献的。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 解答。** 命题 3.4 把均值约束化为 $\int_D f(x)\,dx=m/\lambda$。令 $c=m/(\lambda a)$，则常权重 $c\mathbf{1}_D$ 满足该约束，且方差有限。不属于 $L^2$ 的候选权重按命题 3.5 有无穷方差，不可能达到最小值。

对任一属于 $L^2$ 的候选权重，$\int_D(f-c)\,dx=0$。展开 $f=(f-c)+c$ 的平方并积分，得到
$$
\int_D f^2\,dx=\int_D(f-c)^2\,dx+ac^2.
$$
由命题 3.5，最小方差是 $\lambda ac^2=m^2/(\lambda a)$。等号恰在 $f=c$ 于 $D$ 上面积几乎处处成立时取得，因为非负的平方差积分为零恰好意味着平方差几乎处处为零。因此，达到最小值的权重正是与 $c\mathbf{1}_D$ 面积几乎处处相同的那些权重，包括 $m=0$ 时的零权重。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 解答。** 权重处处有限，并且只在有界的单位方窗中非零。按定义 3.1，窗内计数几乎必然有限，所以不论 $\alpha$ 取何值，$I(u_\alpha)$ 都几乎必然有限。

对 $p=1,2$，先沿 $y$ 积分，得到
$$
\int u_\alpha(x)^p\,dx=\int_0^1 t^{-p\alpha}\,dt.
$$
当 $p\alpha<1$ 时，积分等于 $1/(1-p\alpha)$；当 $p\alpha=1$ 时在零端对数发散，当 $p\alpha>1$ 时在零端幂次发散。因此，按命题 3.4，均值在 $0\le\alpha<1$ 时为 $\lambda/(1-\alpha)$，在 $\alpha\ge 1$ 时为 $+\infty$。按命题 3.5 的非负情形，二阶矩有限恰在 $0\le\alpha<1/2$ 时。

对于均值有限的参数，命题 3.5 给出
$$
\operatorname{Var}(I(u_\alpha))=
\begin{cases}
\lambda/(1-2\alpha), & 0\le\alpha<1/2,\\
+\infty, & 1/2\le\alpha<1.
\end{cases}
$$
当 $\alpha\ge1$ 时，均值已不是有限实数，不能按本章的定义把读数减去均值来求方差。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 解答。** 固定 $Q$ 内一点，利用给定的不等式可知 $f$ 在 $Q$ 内有界。因此 $f,s_n$ 都属于 $L^1\cap L^2$。对每个方格 $C$，$s_n$ 的常数取值为 $|C|^{-1}\int_C f(y)\,dy$，故 $\int_C s_n\,dx=\int_C f\,dx$。将等式对各格相加，命题 3.4 就给出两个读数均值相等。

对 $x\in C$，方格直径不超过 $\sqrt{2}/n$，所以
$$
|s_n(x)-f(x)|
\le \frac{1}{|C|}\int_C |f(y)-f(x)|\,dy
\le \frac{\sqrt{2}L}{n}.
$$
两权重之差在窗外为零，且窗面积为 $1$，故 $\int(s_n-f)^2\,dx\le 2L^2/n^2$。按定义 3.2，读数之差是 $I(s_n-f)$，它已有零均值。所以其二阶矩等于方差，由命题 3.5 得
$$
\mathbb E[(I(s_n)-I(f))^2]
=\lambda\int(s_n-f)^2\,dx
\le \frac{2\lambda L^2}{n^2}.
$$

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 解答。** $f_n$ 在紧集 $[1,n+1]\times[0,1]$ 外为零。各 $A_k$ 两两不交且面积为 $1$，所以对 $n>m$，
$$
\int(f_n-f_m)^2\,dx=\sum_{k=m+1}^n \frac1{k^2}.
$$
平方倒数级数收敛，右边随 $m,n\to\infty$ 趋于零，这正是权重在面积 $L^2$ 中的柯西条件。

记 $Y_n=I(f_n)$、$\mu_n=\mathbb E Y_n$、$Z_n=Y_n-\mu_n$。按命题 3.3，
$$
\mu_n=\lambda\sum_{k=1}^n\frac1k,\qquad
\operatorname{Var}(Y_n)=\lambda\sum_{k=1}^n\frac1{k^2}.
$$
$Z_n-Z_m$ 是差权重 $f_n-f_m$ 的带权和减去它自身的均值，故仍由命题 3.3，
$$
\mathbb E[(Z_n-Z_m)^2]=\lambda\sum_{k=m+1}^n\frac1{k^2}\longrightarrow 0.
$$
题给的均方完备性因此保证 $Z_n$ 有均方极限。

原始的 $Y_n$ 则随 $n$ 单调递增，因为加进来的项都是非负的。记其极限为 $Y$，允许 $Y=+\infty$。调和级数发散，所以 $\mu_n\to+\infty$；同时 $\operatorname{Var}(Y_n)$ 有统一的有限上界。对任一正整数 $M$，取 $n$ 足够大使 $\mu_n>M$。在 $Y_n\le M$ 时，$(Y_n-\mu_n)^2\ge(\mu_n-M)^2$，故
$$
\mathbb P(Y\le M)\le\mathbb P(Y_n\le M)
\le\frac{\operatorname{Var}(Y_n)}{(\mu_n-M)^2}.
$$
令 $n\to\infty$，得到 $\mathbb P(Y\le M)=0$。由于 $Y$ 有限的事件是这些事件的可数并，$Y=+\infty$ 几乎必然成立。

</div>

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1 题解。** 在 $A$ 上，$p(u,v)=u+v$。由定理 4.4，留点强度测度为
$$
\mu_R(A)=6\int_0^1\int_0^{1-u}(u+v)\,dv\,du
=6\int_0^1\frac{1-u^2}{2}\,du=2.
$$
三角形 $A$ 的面积为 $1/2$，故 $\mu_D(A)=6/2-2=1$。另半块 $B$ 上的 $p$ 恒等于 $1$，所以 $\mu_R(B)=3$，$\mu_D(B)=0$。因此四个计数相互独立，依次服从
$$
\operatorname{Pois}(2),\quad \operatorname{Pois}(1),\quad
\operatorname{Pois}(3),\quad \operatorname{Pois}(0).
$$
由于 $D(B)=0$ 几乎必然，$D(W)=D(A)$。所求概率为
$$
e^{-2}(1-e^{-3})e^{-1}=e^{-3}(1-e^{-3}).
$$

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2 题解。** 记 $\rho(C)=\int_C p\,d\mu$，$M=\rho(W)>0$。由定理 4.4，$R(A)$ 和 $R(W\setminus A)$ 是独立泊松计数。恰有一个留点且它在 $A$ 内，等价于这两个计数分别是 $1$ 和 $0$。故
$$
\Pr(X\in A\mid R(W)=1)
=\frac{\rho(A)e^{-\rho(A)}e^{-\rho(W\setminus A)}}{Me^{-M}}
=\frac{\int_A p\,d\mu}{\int_W p\,d\mu}.
$$
因为 $0<M\le\mu(W)<\infty$，可以令 $c=M/\mu(W)$。若 $p=c$ 在 $W$ 内 $\mu$ 几乎处处成立，上式就是 $\mu(A)/\mu(W)$。反过来，若两者对所有 $A$ 都相等，则每个 Borel 集 $A\subseteq W$ 都满足 $\int_A(p-c)\,d\mu=0$。取 $A=\{x\in W:p(x)\ge c+1/n\}$，可知这个集合的测度为零；取 $A=\{x\in W:p(x)\le c-1/n\}$ 也一样。对正整数 $n$ 取并，得到 $\mu(\{x\in W:p(x)\ne c\})=0$。所以充要条件是 $p$ 在 $W$ 内对 $\mu$ 几乎处处为常数；由 $M>0$，这个常数为正。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3 题解。** 写 $S_f=\sum_{x\in\Phi\cap W}f(x)$。按定义 4.2，给定原图后是有限次独立的伯努利抽签，因此
$$
\mathbb E[R(W)\mid\Phi]=S_p,\qquad
\mathbb E[D(W)\mid\Phi]=S_{1-p},\qquad
\operatorname{Var}(R(W)\mid\Phi)=S_{p(1-p)}.
$$
给定原图时，$D(W)=\Phi(W)-R(W)$，所以
$$
\operatorname{Cov}(R(W),D(W)\mid\Phi)=-S_{p(1-p)}.
$$
只要窗口内有一个点的保留概率严格介于 $0$ 与 $1$ 之间，这个条件协方差就是负的。

这里 $W$ 有界，原图均匀且单位面积强度为 $\lambda$，所用的权重都是确定性的有界 Borel 函数。若 $\lambda=0$，计数都为零；以下取 $\lambda>0$。命题 3.4 的均值公式 $\mathbb E[S_f]=\lambda\int_W f(x)\,dx$ 和命题 3.5 的方差公式 $\operatorname{Var}(S_f)=\lambda\int_W f(x)^2\,dx$ 都适用。条件协方差的期望为 $-\lambda\int_W p(x)(1-p(x))\,dx$。又因为 $S_p+S_{1-p}=S_1$，两个条件均值的协方差为
$$
\begin{aligned}
\operatorname{Cov}(S_p,S_{1-p})
&=\frac{\operatorname{Var}(S_1)-\operatorname{Var}(S_p)
-\operatorname{Var}(S_{1-p})}{2}\\
&=\frac{\lambda}{2}\int_W\big(1-p(x)^2-(1-p(x))^2\big)\,dx\\
&=\lambda\int_W p(x)(1-p(x))\,dx .
\end{aligned}
$$
两个计数都由平方可积的 $\Phi(W)$ 控制。全协方差公式把无条件协方差写成条件协方差的期望，加上两个条件均值的协方差，因此这两项正好抵消。零协方差本身不推出独立；这里的独立性由定理 4.4 给出。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4 题解。** 给定原图，一个位于 $x$ 的点进入三类的概率依次为
$$
r_1(x)=1-p(x),\qquad r_2(x)=p(x)(1-q(x)),\qquad
r_3(x)=p(x)q(x).
$$
三项之和为 $1$。记三张图为 $Z_1,Z_2,Z_3$。取 $W$ 中任意有限组互不相交的 Borel 集 $C_i$，给计数 $Z_j(C_i)$ 配上变量 $z_{ij}\in[0,1]$。给定原图，位于 $C_i$ 的一个点的平均因子为 $h(x)=\sum_{j=1}^3 r_j(x)z_{ij}$。不同点使用独立随机数，故各点的因子相乘。因为 $\mu(W)<\infty$，可以对 $\bigcup_i C_i$ 用引理 4.3。联合生成函数为
$$
\exp\!\left(\sum_i\int_{C_i}(h(x)-1)\,d\mu(x)\right)
=\prod_i\prod_{j=1}^3
\exp\!\left((z_{ij}-1)\int_{C_i}r_j(x)\,d\mu(x)\right).
$$
由式 (4.2) 和生成函数的唯一性，这些计数相互独立，且各自是参数为 $\int_{C_i}r_j\,d\mu$ 的泊松计数。这既验证了三张图各自的泊松性质，也给出了它们的强度测度：第 $j$ 张图在 $C\subseteq W$ 上的强度测度是 $\int_C r_j\,d\mu$。

为检验整张图的独立性，把三边任意有限组计数所用的区域细分成公共的不相交小块，如定理 4.4 的证明。每边的计数向量由本方的小块计数决定，于是三个向量相互独立。对三个有限计数事件族逐一用 $\pi$–$\lambda$ 定理延伸，得到三张图生成的 $\sigma$ 代数相互独立。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5 题解。** 固定硬币结果时，原图的分布不变，保留函数确定，定理 4.4 适用。无论硬币是哪一面，留点和删点在全窗的强度测度都是
$$
\frac{3a}{4}+\frac{a}{4}=a.
$$
因此在两个条件下，$R(W)$ 和 $D(W)$ 的联合分布都是两个独立的 $\operatorname{Pois}(a)$ 分布的乘积。不再给定硬币结果时，混合的是同一个联合分布。所以对任意非负整数 $r,d$，
$$
\Pr(R(W)=r,\ D(W)=d)=e^{-2a}\frac{a^{r+d}}{r!\,d!}.
$$

区域计数却不同。正面时，$R(A),R(B),D(A)$ 的条件均值依次是 $3a/4,a/4,a/4$；反面时依次是 $a/4,3a/4,3a/4$。每种结果下这三个计数都相互独立，仍由定理 4.4 保证。因此，无论取 $Y=R(B)$ 还是 $Y=D(A)$，两种结果下 $R(A)Y$ 的条件期望都为 $3a^2/16$。而 $R(A)$ 与 $Y$ 的无条件均值都为 $a/2$。两种情形的无条件协方差都是
$$
\operatorname{Cov}(R(A),Y)=\frac{3a^2}{16}-\frac{a^2}{4}
=-\frac{a^2}{16}.
$$
取 $Y=R(B)$，说明不相交区域的留点计数不独立，故 $R$ 不是泊松过程。取 $Y=D(A)$，说明两张图的计数不独立，故 $R,D$ 作为过程也不独立。两个总数的联合分布没有记录下硬币把探测机会偏向了哪一边。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 解**　由第四章定义 4.1 的不交窗口独立性和两个来源的独立性，窗口 $A$ 内的一对来源计数与窗口 $B$ 内的一对来源计数独立。条件事件分别限制这两对计数各自的和，故在条件下两对计数仍独立：任意两个分别涉及这两对计数的事件，其条件联合概率的分子和分母都可按窗口分解。

对其中一个窗口，设两个来源计数 $X,Y$ 的均值为 $\alpha,\beta$。由命题 5.2，$X+Y$ 服从 $\operatorname{Pois}(\alpha+\beta)$。对 $k=0,1,2$，
$$
\Pr(X=k\mid X+Y=2)
=\frac{e^{-\alpha}\alpha^k/k!\;e^{-\beta}\beta^{2-k}/(2-k)!}
       {e^{-(\alpha+\beta)}(\alpha+\beta)^2/2!}
=\binom{2}{k}\left(\frac{\alpha}{\alpha+\beta}\right)^k
             \left(\frac{\beta}{\alpha+\beta}\right)^{2-k}.
$$
因此给定两个总数后，$N_1(A)\sim\operatorname{Bin}(2,2/5)$、$N_1(B)\sim\operatorname{Bin}(2,1/5)$，联合分布是这两个二项分布的乘积。总数恰为 $1$ 的条件概率为
$$
\frac{12}{25}\frac{16}{25}+\frac{9}{25}\frac{8}{25}
=\frac{264}{625}.
$$

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2 解**　先固定 $a>0$。取一列互不相交、半径为 $a/4$ 的闭圆盘。每个圆盘内至少有两点的概率相同，记为 $p$。因为圆盘的泊松均值 $\lambda\pi(a/4)^2$ 为正，恰有两点的概率为正，所以 $p>0$。两点之间的距离至多为 $a/2<a$。按第四章定义 4.1，前 $m$ 个圆盘都没有出现这一事件的概率是 $(1-p)^m$，趋于零。因此几乎必然有一对点相距小于 $a$。

再固定 $b>0$。取一列互不相交、半径为 $2b$ 的闭圆盘，在每个圆盘内取半径为 $b/2$ 的同心小圆盘。所求事件是小圆盘内恰有一点，外圆盘剩余部分没有点。由两个不交区域的计数独立，其概率为
$$
\lambda\pi(b/2)^2 e^{-\lambda\pi(2b)^2}>0.
$$
一旦事件发生，小圆盘中的点与外圆盘外的任何点相距至少 $2b-b/2>b$。各外圆盘中的事件独立，同样用前 $m$ 次都不发生的概率取极限，可知几乎必然存在最近邻距离大于 $b$ 的点。

对每个正整数 $k$，同时施用 $a=1/k$ 和 $b=k$ 的结论。可数个概率为一的事件的交仍有概率一，故同一张点图上的下确界为 $0$、上确界为 $+\infty$。

</div>





<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3 解。** 两个来源在左半窗的强度分别是 $\int_0^{1/2}2x\,\mathrm{d}x=1/4$ 与 $3/4$，在右半窗则是 $3/4$ 与 $1/4$。条件事件按不交窗口分解，且两份独立来源的计数在给定和为一时取第一类的概率是其强度占比（同练习 5.1 的计算）。所以两个点都来自第一张图的概率为 $(1/4)(3/4)=3/16$。若只给定整窗恰有两个点，两来源在整窗的强度各为 $1$，第一类总数服从 $\operatorname{Bin}(2,1/2)$，故两点皆来自第一类的概率为 $1/4$。后一条件把两点落在哪半窗也一并平均掉了，不是说两半窗的来源概率相同。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 解。** 单份点对生成函数的条件平均因子为 $s=1-p+pz$，因此 $\mathbb E[z^K\mid S(B)]=s^{S(B)}$。沿用例题 5.4 的记号，独立的 $C(B),U(B),V(B)$ 分别贡献 $s^{2C(B)},s^{U(B)},s^{V(B)}$，得到
$$
\mathbb E[z^K]=\exp\!\big(c(s^2-1)+(u+v)(s-1)\big).
$$
给定 $S(B)$ 的条件均值、方差分别为 $pS(B),p(1-p)S(B)$。用全方差公式及例题 5.4，得到
$$
\operatorname{Var}(K)-\mathbb E K
=p^2\big(\operatorname{Var}(S(B))-\mathbb E S(B)\big)=2p^2c>0.
$$
所以即使每一份确实独立抽签，余下的计数仍不是泊松变量。第四章的抽稀定理需要被抽稀的原图就是泊松图，而这里没有这个前提。

</div>

<div data-mb-solution="ch05-ex05-answer" data-mb-for="ch05-ex05">

**练习 5.5 解**　记 $m=\mathbb E T$、$v=\operatorname{Var}(T)$。给定 $T$，$N(A)$ 的均值和方差都等于 $T|A|$。由全方差公式，
$$
\operatorname{Var}(N(A))=m|A|+v|A|^2.
$$
由第四章定义 4.1，给定 $T$ 后不交窗口的计数独立，所以
$$
\mathbb E[N(A)N(B)\mid T]=T^2|A||B|.
$$
另一方面，两边缘计数的无条件均值分别是 $m|A|$、$m|B|$。因此
$$
\operatorname{Cov}(N(A),N(B))
=|A||B|\big(\mathbb E T^2-m^2\big)=v|A||B|.
$$

如果无条件的 $N$ 是泊松点过程，不交窗口的计数必须独立，协方差为零。取面积都为正的两个窗口，得到 $v=0$，即 $T=m$ 几乎必然。反过来，若 $T$ 几乎必然为常数，所有有限组计数的条件分布都固定在该强度的泊松分布上，取无条件分布也不改变它们。故充分必要条件是 $T$ 几乎必然为常数，其中包括常数为零的情形。

</div>

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**练习 6.1 题解。** 令 $\alpha=\mu(A\setminus B)$、$\beta=\mu(B\setminus A)$、$\gamma=\mu(A\cap B)$。参数函数 $s\mathbf1_A+t\mathbf1_B$ 在这三个不交区域上的值分别为 $s,t,s+t$。由式（6.1），
$$
\mathbb E e^{-sN(A)-tN(B)}
=\exp\bigl(-\alpha(1-e^{-s})-\beta(1-e^{-t})-\gamma(1-e^{-s-t})\bigr).
$$
写这三个区域的计数为 $U,V,Z$，则 $N(A)=U+Z$、$N(B)=V+Z$，且 $U,V,Z$ 相互独立。由泊松二阶矩有限，展开协方差只有 $\operatorname{Var}(Z)=\gamma$ 留下。因而独立必有 $\gamma=0$；反过来若 $\gamma=0$，$Z$ 几乎必然为零，剩下的 $U,V$ 独立，结论成立。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**练习 6.2 题解。** 将原图的每一份 $x$ 送到 $\varphi(x)$，得到的计数在集合 $B$ 上是 $N(\varphi^{-1}(B))$。若 $B$ 有界，则后者是参数 $\nu(B)$ 的泊松变量，几乎必然有限。用可数个有界方窗覆盖 $\mathbb R^k$ 并取共同的全概率事件，就得到局部有限图；在异常事件上可置为空图。每个有界集合计数是可测的，故定义了随机点图。

对目标空间上的非负有限值有界支撑简单函数 $g$，新点图的 $g$ 权重和是原图的 $g\circ\varphi$ 权重和。代入式（6.1）并由像测度的积分定义得到
$$
\mathbb E e^{-N(g\circ\varphi)}
=\exp\!\left(-\int_{\mathbb R^d}(1-e^{-g\circ\varphi})\,d\mu\right)
=\exp\!\left(-\int_{\mathbb R^k}(1-e^{-g})\,d\nu\right).
$$
定理 6.4 的逆命题便给出其整个律为 $\operatorname{PPP}(\nu)$。在取整的例子中，每个整数 $j$ 的原像是 $[j,j+1)$，故 $\nu=\sum_{j\in\mathbb Z}\lambda\delta_j$。当 $\lambda>0$ 时，一个整数处的 $\operatorname{Pois}(\lambda)$ 计数有正概率至少为二，所以不同原点映到同一整数的份数不能合并为一份。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**练习 6.3 题解。** 取 $D=B_1\cup B_2$。在命题 6.3 的有限窗表示中，$K=N(D)\sim\operatorname{Pois}(2)$。给定 $K$，各份贡献是相互独立的跳幅，取 $1$ 的概率为 $(1/2)/2=1/4$、取 $2$ 的概率为 $(3/2)/2=3/4$。于是 $N(f)$ 的律等于 $\sum_{i=1}^K J_i$，其中 $(J_i)$ 可取为独立于 $K$ 的独立同分布跳幅列。对 $u\ge0$，条件 Laplace 变换是 $(e^{-u}/4+3e^{-2u}/4)^K$，所以无条件变换为
$$
\exp\!\left(\tfrac12(e^{-u}-1)+\tfrac32(e^{-2u}-1)\right).
$$
要得到总和 $2$，可以是一份且跳幅为 $2$，也可以是两份且两个跳幅均为 $1$；没有第三种方式。概率为
$$
e^{-2}\frac{2}{1!}\frac34+
e^{-2}\frac{2^2}{2!}\left(\frac14\right)^2
=\frac{13}{8}e^{-2}.
$$

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**练习 6.4 题解。** 两个函数都不超过 $1$。由于每个区间长为 $1$，$\int(1\wedge f)\,dx=\sum_{n\ge1}1/n=\infty$，而 $\int(1\wedge g)\,dx=\sum_{n\ge1}1/n^2<\infty$，后一收敛也可用积分比较得到。定理 6.5 给出 $N(f)=+\infty$ 几乎必然、$N(g)<\infty$ 几乎必然，且 $\mathbb E N(g)=\sum_{n\ge1}1/n^2$。

因为 $g$ 在每个区间 $[n,n+1)$ 都严格为正，$N(g)=0$ 当且仅当这些区间都无点。前 $m$ 个区间的合计强度为 $m$，没有点的概率是 $e^{-m}$；取这些递减事件的概率极限得到 $\mathbb P\{N(g)=0\}=0$。所以有限随机和并不要求只有有限个非零贡献。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**练习 6.5 题解。** 定理 6.4 给出 $0<L_\mu(f)\le1$，故所给非负密度的期望为 $1$。记新期望为 $\mathbb E_f$。对任意非负有界支撑的有限值简单函数 $g$，由非负积分的可加性，
$$
\mathbb E_f e^{-N(g)}
=\frac{L_\mu(f+g)}{L_\mu(f)}.
$$
这里使用的点态恒等式为
$$
1-e^{-(f+g)}=(1-e^{-f})+e^{-f}(1-e^{-g}).
$$
即使 $f=+\infty$，按 $e^{-\infty}=0$ 也成立。第一项积分有限是题设；第二项的积分至多为 $g$ 的有界支撑上的 $\mu$ 测度，所以两项都有限。用式（6.1）消去第一项的指数，即得
$$
\mathbb E_f e^{-N(g)}
=\exp\!\left(-\int (1-e^{-g}) e^{-f}\,d\mu\right).
$$
测度 $e^{-f}\mu$ 不超过 $\mu$，仍局部有限；由定理 6.4 的逆命题，点图律为 $\operatorname{PPP}(e^{-f}\mu)$。整个消去只涉及有限的指数积分，不出现无穷减无穷。

</div>

## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**练习 7.1 题解。** 在原概率下 $K=N(D)\sim\operatorname{Pois}(a)$。按 $K/a$ 加权以后，对每个整数 $k\ge1$，
$$
\mathbb P_{\rm w}\{K=k\}
=\frac{k}{a}\frac{e^{-a}a^k}{k!}
=\frac{e^{-a}a^{k-1}}{(k-1)!}.
$$
$k=0$ 的加权概率为零，故此时 $K-1\sim\operatorname{Pois}(a)$，它正是删去被选中份后的计数。因此加权实验中“唯一一份”的概率为 $e^{-a}$。在只条件化为非空的实验中，该概率为
$$
\frac{\mathbb P\{K=1\}}{\mathbb P\{K>0\}}
=\frac{ae^{-a}}{1-e^{-a}} .
$$
两者之比为 $a/(1-e^{-a})>1$，因为 $1-e^{-a}=\int_0^a e^{-u}\,du<a$。已经条件化为非空并不等于按点数对图加权。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**练习 7.2 题解。** 由例题 7.4，位置 $x$ 的留点强度是 $\lambda e^{-\lambda\ell(x)}dx$，其中 $\ell(x)$ 是 $[x-r,x+r]\cap[0,L]$ 的长度。对 $0\le x<r$，有 $\ell(x)=x+r$；对 $r\le x\le L-r$，有 $\ell(x)=2r$；对 $L-r<x\le L$，有 $\ell(x)=L-x+r$。后者与第一段积分相等，故期望等于
$$
2\lambda\int_0^r e^{-\lambda(x+r)}\,dx+\lambda(L-2r)e^{-2\lambda r}
=2(e^{-\lambda r}-e^{-2\lambda r})+\lambda(L-2r)e^{-2\lambda r}.
$$
若 $r=L/2$，中段长度为零，公式仍成立。与全实线比较，端点附近没有窗外过程点充当邻居，所以不能把留点强度恒定地乘同一个因子。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**练习 7.3 题解。** 在式（7.3）中取 $G(x,y,\eta)=\mathbf1_B(x)\mathbf1_B(y)\mathbf1_{\{x=y\}}$。同址但不同份的有序对都被计入；无序对是其一半。由 Tonelli，
$$
\frac12\int_B\int_B\mathbf1_{\{x=y\}}\,d\mu(y)\,d\mu(x)
=\frac12\int_B\mu(\{x\})\,d\mu(x)
=\frac12\sum_{\substack{x\in B\\\mu(\{x\})>0}}\mu(\{x\})^2 .
$$
最后一步成立，因为 $B$ 的强度有限，每个下界 $1/n>0$ 只能有有限个原子质量达到它，故正原子至多可数；在其余位置被积函数为零。若 $\mu$ 无原子，任一有界窗的同址对数是期望为零的非负整数，几乎必然为零。对覆盖全空间的可数立方窗取共同的全概率事件，就得到整张图几乎必然没有同址重数。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**练习 7.4 题解。** 写 $B_x=\overline B(x,r)$。考虑位于窗 $W$ 内的有序两份点 $x,y$。如果 $\|x-y\|\le r$，它们互为邻居，不能同时被计为孤立点。若 $\|x-y\|>r$，它们同时被计入当且仅当删去这两份后的图在 $B_x\cup B_y$ 中没有点。对
$$
G(x,y,\eta)=\mathbf1_W(x)\mathbf1_W(y)
 \mathbf1_{\{\|x-y\|>r\}}\mathbf1_{\{\eta(B_x\cup B_y)=0\}}
$$
使用式（7.3），再用泊松零点概率，得到
$$
\mathbb E[I_r(W)(I_r(W)-1)]
=\int_W\int_W \mathbf1_{\{\|x-y\|>r\}}e^{-\mu(B_x\cup B_y)}
\,d\mu(y)\,d\mu(x).
$$
令 $m=\int_W e^{-\mu(B_x)}\,d\mu(x)$，这由例题 7.4 等于均值。由于 $W$ 有界而 $I_r(W)\le N(W)$，二阶矩有限。由 $I^2=I(I-1)+I$，方差为
$$
m+\int_W\int_W\left[
 \mathbf1_{\{\|x-y\|>r\}}e^{-\mu(B_x\cup B_y)}
 -e^{-\mu(B_x)-\mu(B_y)}
\right]\,d\mu(y)\,d\mu(x).
$$
球不相交且两点距离超过 $r$ 时，括号中的两项恰好抵消；球有交叠时，必须用并集，而不能把两个零点概率直接相乘。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**练习 7.5 题解。** 任取不交有界 Borel 集 $B_i$，令 $K_i=M(B_i)$、$a_i=\mu(B_i)$、$P(z)=\mathbb E\prod_i z_i^{K_i}$。对 $z_i\in(0,1)$，这个函数可对每个 $z_j$ 求偏导。原因是在 $z_j$ 的任意闭子区间 $[c,r]\subset(0,1)$，$kz_j^{k-1}\le kr^{k-1}$（$k\ge1$），且右边对整数 $k$ 一致有界。其余因子都不超过 $1$，故可用支配收敛交换偏导和期望，无须预设 $K_j$ 的期望有限。

把题给的 $F$ 代入式（7.1）。左边按 $x$ 只遍历 $B_j$ 中的 $K_j$ 份，每删去一份就把 $z_j$ 的幂减一，故等于 $\partial_j P(z)$，$K_j=0$ 时相应项为零。右边等于 $a_jP(z)$，所以
$$
\partial_j P(z)=a_jP(z)\qquad(1\le j\le m).
$$
因此 $\exp(-\sum_i a_i z_i)P(z)$ 沿每条坐标都不变，在立方体 $(0,1)^m$ 上是常数。让全部 $z_i\uparrow1$；局部有限性令每个 $K_i$ 有限，被积量有界且趋于 $1$，所以 $P(z)\to1$。常数由此等于 $\exp(-\sum_i a_i)$，得到
$$
P(z)=\prod_{i=1}^m e^{a_i(z_i-1)} .
$$
它正是相互独立的 $\operatorname{Pois}(a_i)$ 向量的生成函数。由引理 6.2 和命题 6.3，所有此类计数律决定整张图，故 $M\sim\operatorname{PPP}(\mu)$。

</div>

## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**练习 8.1 题解。** 强度 $R$ 的均值是 $2/3$，方差是 $2/9$。窗口的随机泊松均值为 $2R$，自身均值 $4/3$、方差 $8/9$，故计数均值 $4/3$、方差 $4/3+8/9=20/9$。在式（8.4）中分别取 $k=0,1$，
$$
\mathbb P(N(A)=0)=(3/5)^2=9/25,\qquad
\mathbb P(N(A)=1)=2(3/5)^2(2/5)=36/125 .
$$
这里 $8/9$ 是日与日之间强度变化贡献的方差，不是给定某天强度时的泊松波动。

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**练习 8.2 题解。** 不交窗的条件协方差为零，混合后为 $\operatorname{Cov}(R,2R)=2\operatorname{Var}(R)>0$。对任意 $r>0$，给定 $R=r$ 时两计数独立泊松，参数为 $r,2r$。在总数为 $3$ 的事件里，用联合泊松概率除以总数的概率，得
$$
\mathbb P(N(A)=j\mid N(A)+N(B)=3,\ R=r)
=\binom 3j(1/3)^j(2/3)^{3-j}.
$$
这个答案不随 $r$ 变；$R=0$ 时总数为 $3$ 的概率是零。因此只给定总数也得到同样的分布，恰一个的概率为 $4/9$。此时 $N(B)=3-N(A)$，条件协方差为 $-\operatorname{Var}(N(A)\mid N(A)+N(B)=3)=-2/3$。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**练习 8.3 题解。** 两窗强度质量是等可能的 $(4,0),(0,4)$，各边际均值为 $2$、方差为 $4$，且乘积恒零，故强度的协方差为 $-4$。由式（8.3），计数同样的均值为 $2$，方差为 $2+4=6$，协方差仍为 $-4$。每次总强度都等于 $4$，故两窗都空的概率为 $e^{-4}$；各窗单独空的概率为 $(1+e^{-4})/2$。乘积与联合概率之差为 $(1-e^{-4})^2/4>0$。两扇窗争的是同一份强度，并不是泊松条件下彼此影响。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**练习 8.4 题解。** $R$ 均值为 $1$，$S=(R-1)^2$ 均值为 $2/3$，又 $\mathbb E(RS)=(0+0+2)/3=2/3$，所以两强度不相关，两窗不交使计数协方差也为零。令 $a=e^{-1}$，给定强度时用泊松空窗公式，得
$$
\mathbb P(N(A)=N(B)=0)=(2a+a^3)/3,\quad
\mathbb P(N(A)=0)\mathbb P(N(B)=0)=(1+a+a^2)(1+2a)/9.
$$
联合概率减去乘积是 $(a-1)^3/9<0$。空窗事件不是独立的，因此计数不独立，尽管这一依赖在协方差里没有留下痕迹。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**练习 8.5 题解。** 有限计数二阶矩给出 $\Lambda(A)$ 的有限二阶矩，因为给定 $\Lambda$ 的计数二阶矩是 $\Lambda(A)+\Lambda(A)^2$。于是式（8.3）与题设推出 $\operatorname{Var}\Lambda(A)=0$，即 $\Lambda(A)=\mathbb E\Lambda(A)$ 几乎必然。所有有理半开矩形可数，取这些概率一事件的交，得到同一次抽样中在全部此类矩形上同时相等。写 $\mu=\mathbb E\Lambda$；它是测度，由有理盒子包住任意有界集可见局部有限。矩形族对有限交封闭（加入空集），生成 Borel 集，并存在一列这样的有界盒子覆盖全空间。由各盒子上有限测度的唯一性再取递增极限，得到 $\Lambda=\mu$ 几乎必然。所以条件泊松律已经不随实际抽到的 $\Lambda$ 变化，$N\sim\operatorname{PPP}(\mu)$。

</div>

## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**练习 9.1 题解。** 写 $C=N_{\mathrm{par}}(A)\sim\operatorname{Pois}(\lambda|A|)$，则 $N(A)=2C$。所以 $\mathbb P(N(A)=2j)=e^{-\lambda|A|}(\lambda|A|)^j/j!$，奇数概率为零。线性变换给出均值 $2\lambda|A|$、方差 $4\lambda|A|$，空窗概率 $e^{-\lambda|A|}$。若有 Cox 表示，则因 $\mathbb P(N(A)>0)>0$，必须有 $\mathbb P(\Lambda(A)>0)>0$。局部有限性使 $\Lambda(A)$ 有限，因此 $\mathbb E[\Lambda(A)e^{-\Lambda(A)}]>0$，即 $\mathbb P(N(A)=1)>0$，与偶数计数矛盾。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**练习 9.2 题解。** 此处 $\lambda=3$、$m_1=2$、$m_2=2$，所以 $\rho=6$，
$$
g(w)=1+\frac{(2-|w|)_+}{24}.
$$
对 $A=[0,1]$，三角形核在 $A\times A$ 上是 $(2-|y-z|)/4$。因为 $\int_0^1\int_0^1|y-z|\,dy\,dz=2\int_0^1 y^2/2\,dy=1/3$，有 $\int q_A^2=(2-1/3)/4=5/12$。代入式（9.3），均值为 $6$，方差是 $6+3\cdot2\cdot5/12=17/2$。增加的 $5/2$ 完全来自同母的不同份点对。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**练习 9.3 题解。** 能给 $A$ 供点的母点都在 $[-1,2]$，能给 $B$ 供点的母点都在 $[s,3+s]$。$s>2$ 时两区不交；$s=2$ 时只交于端点 $2$，该点的母点强度为零，几乎必然没有母点，仍可把两区视为独立来源。若 $0\le s<2$，在 $A$ 的右缘与 $B$ 的左缘附近选足够窄的两个正长度子区间，其中所有位置对的距离都严格小于 $2$。三角形核 $(2-|y-z|)_+/4$ 在这些对子上正，因此式（9.3）的同簇贡献严格大于零。$s=0$ 时两个观察窗只共享一个端点，没有 Lebesgue 体积，不会改变这一结论。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**练习 9.4 题解。** 给定窗内有 $C$ 个母点，$C$ 个独立的 $\operatorname{Pois}(m)$ 相加，故条件计数服从 $\operatorname{Pois}(mC)$。这里 $C\sim\operatorname{Pois}(\lambda t)$，所以
$$
\mathbb P(N(A)=0)=\mathbb E e^{-mC}=e^{-\lambda t(1-e^{-m})}.
$$
由簇过程公式，$m_1=m,m_2=m^2,q_A=\mathbf1_A$，故均值 $\lambda tm$、方差 $\lambda t(m+m^2)$。命题 9.6 的强度 $mC$ 给出同一空窗概率，而式（8.3）再将其均值与方差合成相同的计数均值、方差。等均值泊松的空窗概率为 $e^{-\lambda tm}$，因为 $1-e^{-m}<m$，所以簇窗的空窗概率更高。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**练习 9.5 题解。** 第一种的 $m_1=1,m_2=1$，第二种的泊松前两个阶乘矩也都是一，因此 $\rho$ 和式（9.4）的 $g$ 相同。令 $q=q_A(x)$，第一种的 $H(1-q)=1-q+q^2/2$，第二种为 $e^{-q}$。当 $q>0$，Taylor 公式的三阶余项为负，故第一种的 $H(1-q)$ 更大。正体积窗口满足 $\int q_A(x)\,dx=|A|>0$，所以 $q_A>0$ 在一个正测度集合上。由式（9.2），第一种的空窗概率严格更高。又因为重叠核积分为一，$\rho\int(g-1)=m_2/m_1$。按子点数选择母簇时，簇大小 $k$ 的权重是 $k\mathbb P(K=k)/m_1$；选中一份子点后它有 $k-1$ 个同簇伙伴，权重下的均值正是 $\sum_k(k-1)k\mathbb P(K=k)/m_1=m_2/m_1$。

</div>


## 第十章

<div data-mb-solution="ch10-ex01-answer" data-mb-for="ch10-ex01">

**练习 10.1 解答。** 空集、两个单点及双点的未归一化权重依次是 $1,2,2,3$；总和为八，除以八即是所求概率。矩阵相乘得到
$$
K=\frac18\begin{pmatrix}5&1\\1&5\end{pmatrix},
\qquad
\operatorname{Cov}(I_1,I_2)=3/8-(5/8)^2=-1/64.
$$
点数分布在 $0,1,2$ 上的质量分别是 $1/8,4/8,3/8$，故均值 $5/4$、二阶矩 $2$，方差 $7/16$。也可直接用两个指示之和求方差：两项方差共 $2(5/8)(3/8)$，再加两倍协方差 $-2/64$，同样得到 $7/16$。

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

**练习 10.2 解答。** 对角核的主子行列式是相应对角元的乘积，所以所有包含概率都与成功概率依次为 $1/4,1/2,3/4$ 的三个独立 Bernoulli 指示生成的候选集合一致。由完整子集的容斥公式，二者分布相同。均值为 $3/2$，方差为 $3/16+1/4+3/16=5/8$。若保留这三个对角元，但让 $K_{12}=K_{21}=1/8$（其余非对角仍为零），则 $K$ 和 $I-K$ 的前两阶块的对角为正且行列式分别是 $7/64,23/64$，仍满足 $0\le K\le I$；但现在两个指示协方差为 $-1/64$，故相同对角不保证独立。

</div>

<div data-mb-solution="ch10-ex03-answer" data-mb-for="ch10-ex03">

**练习 10.3 解答。** $v$ 为单位向量，因此 $K=vv^{\mathsf T}$ 是秩一正交投影。命题 10.3 给 $|X|=1$ 几乎必然。各单点同时也是包含事件，概率 $v_i^2$ 依次为 $1/9,4/9,4/9$；其余子集的概率均为零。总是保留一个点，并不指定保留的点；每个指示各自仍是非退化 Bernoulli 变量。

</div>

<div data-mb-solution="ch10-ex04-answer" data-mb-for="ch10-ex04">

**练习 10.4 解答。** 对不交集，$N_A,N_B$ 的协方差是所有跨集的指示协方差之和，故
$$
\operatorname{Cov}(N_A,N_B)=-\sum_{i\in A,\ j\in B}K_{ij}^2.
$$
在生成式中把 $A$ 内的 $t_i$ 取为 $-1$、其余取为零，左侧恰为不含 $A$ 内任何点的概率。右侧按先取 $A$ 再取补集的顺序，有下侧单位块而下左为零，所以化成 $\det(I-K_A)$。$A$ 为空时延用空行列式为一。

</div>

<div data-mb-solution="ch10-ex05-answer" data-mb-for="ch10-ex05">

**练习 10.5 解答。** 两核都给每个点的概率 $1/2$，总点数均值是一。$K^{(1)}$ 是两个独立的 Bernoulli$(1/2)$，总点数方差 $1/2$，空集概率 $1/4$。$K^{(2)}$ 是秩一投影，固定留下一个点，故总方差和空集概率均为零。两个边际即使逐点相同，也不足以决定总波动。

</div>

## 第十一章

<div data-mb-solution="ch11-ex01-answer" data-mb-for="ch11-ex01">

**练习 11.1 解答。** 记 $x=\lambda V$，展开指数得 $\rho_1=\lambda-V\lambda^2+O(\lambda^3)$、$\rho_2=\lambda-(V/2)\lambda^2+O(\lambda^3)$，所以
$$
\rho_2-\rho_1=(V/2)\lambda^2+O(\lambda^3).
$$
任意 $\lambda>0$ 时，$\rho_2-\rho_1=[1-(1+x)e^{-x}]/V>0$，因为 $e^x>1+x$。共享同一张母图时，I 型能留下的点没有邻居，当然也没有更小标记的邻居，因此一定能被 II 型留下；后者还可以留下某些有邻居但自己最优先的母点。

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

**练习 11.2 解答。** 一维每段半径为一的邻域长 $V=2$；中心间隔 $3/2$，重叠长度 $a=2-3/2=1/2$。代入 (11.3) 得
$$
\rho_2^{(2)}(3/2)=\frac43\left[\frac{1-e^{-2}}2-\frac{2(1-e^{-7/2})}{7}\right].
$$
由于 $a>0$，(11.2) 的被积项严格超过可分离的 $e^{-2(u+w)}$，所以此值严格大于 $\rho_2^2=(1-e^{-2})^2/4$。不必靠将指数近似为小数来判别符号。

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

**练习 11.3 解答。** 对 $r<s<2r$，有 $0<a(s)<V$，I 型给 $g_1=e^{\lambda a}\to\infty$。对 II 型，(11.3) 中指数项全部趋零，极限的二阶密度为 $2/[V(2V-a)]$，除以 $\lim\rho_2^2=1/V^2$ 得 $g_2\to2V/(2V-a)$。对 $s>2r$，$a=0$，两型都恰有 $g_i=1$，并非只有极限成立。I 型的原强度及原二阶密度都会趋零，但 $g_1$ 是这两个消失量的比值（分母是强度平方），须比较它们的衰减速度。

</div>

<div data-mb-solution="ch11-ex04-answer" data-mb-for="ch11-ex04">

**练习 11.4 解答。** 窗口直径至多 $r$，其计数只能是零或一。从各自的期望 $\rho_2|A|,\rho_2|B|$ 读出两个 Bernoulli 概率；这一推导也自动给出参数不超过一。它们所需的母点区域分别为 $A,B$ 的 $r$ 邻域，间距条件保证不交，故计数独立。两窗同时非空的概率是 $\rho_2^2 |A||B|$。

</div>

<div data-mb-solution="ch11-ex05-answer" data-mb-for="ch11-ex05">

**练习 11.5 解答。** 原母图首尾相距 $3r/2>r$，相邻点却均在对方半径内。I 型中三点都有邻居，全部删除。II 型中第一点标记最小，保留；中间点受第一点阻挡，最后一点受中间点阻挡，因此也删去。逐点规则不同：第一点保留，中间点已被删、无权阻挡，最后一点离第一点超过 $r$，因此首尾都留下。所有距离和标记比较都是严格的；若用三个足够小的空间及标记小区间代替精确值，再禁止周围其他点，这种差异也在泊松模型下以正概率发生。

</div>

## 第十二章

<div data-mb-solution="ch12-ex01-answer" data-mb-for="ch12-ex01">

**练习 12.1 解答。** 初始累积率为 $\int_0^t2s\,ds=t^2$，故 $\Pr(T_1>t)=e^{-t^2}$。第 $n+1$ 个重标度间隔是
$$
\int_{T_n}^{T_{n+1}}2s\,ds=T_{n+1}^2-T_n^2.
$$
原时钟中，从 $T_n=t$ 开始再等 $u$ 的生存概率为 $\exp(-2tu-u^2)$。当 $n\ge1$，$T_n>0$ 几乎必然，故对任意 $u>0$，再对起始时刻取平均后严格小于 $e^{-u^2}$；原等待长度并不同分布。条件时钟消掉的是这种由时刻决定的速率变化。

</div>

<div data-mb-solution="ch12-ex02-answer" data-mb-for="ch12-ex02">

**练习 12.2 解答。** 累积率为 $A(u)=r(u-d)_+$；在前 $d$ 的等待尾概率是 $1$，之后是 $\exp[-r(u-d)]$，故等待分布为 $d+X$，其中 $X\sim\operatorname{Exp}(r)$。重标度间隔是 $rX\sim\operatorname{Exp}(1)$。尽管 $A$ 在死区全取零，发生时刻由于该区间速率为零，进入这段的概率是零，边界处也没有原子，因此没有把正概率挤到新时钟的零点。

</div>

<div data-mb-solution="ch12-ex03-answer" data-mb-for="ch12-ex03">

**练习 12.3 解答。** 总率是 $5$，故第一等待为 $\operatorname{Exp}(5)$。第一类与时刻的联合密度是 $2e^{-5u}$，除以总到达密度 $5e^{-5u}$，得到第一类比例 $2/5$，不依赖给定的到达时刻。错写为 $1/2$ 不会改变总累积率 $5u$，所以只检查时间间隔无法发现该错误；还需要用已观察的标记与条件标记比例比较。

</div>

<div data-mb-solution="ch12-ex04-answer" data-mb-for="ch12-ex04">

**练习 12.4 解答。** $A(u)=\nu u+(a/\beta)(1-e^{-\beta u})$。若 $\nu=0$，累积时钟的上限为 $L=a/\beta$，永久等待的概率是 $e^{-L}$。只有抽到指数种子的 $E<L$ 才产生一个有限时刻，故在确有事件时，
$$
\Pr(E\le x\mid T_{n+1}<\infty)=\frac{1-e^{-x}}{1-e^{-L}},\qquad 0\le x\le L .
$$
小于零时为零，大于 $L$ 时为一；这不是无截断的单位指数分布。$\nu>0$ 时则无这个有限总时钟的限制。

</div>

<div data-mb-solution="ch12-ex05-answer" data-mb-for="ch12-ex05">

**练习 12.5 解答。** 以同一列独立单位指数种子 $E_i$ 作反解。每段 $A_n(u)\le Mu$，所以第 $n$ 个时刻不早于 $\sum_{i=1}^n E_i/M$，如提前终止就把后续时刻记为无穷。令 $N_0(v)=\#\{n\ge1:\sum_{i=1}^n E_i\le v\}$，这是单位率泊松计数，于是路径上 $N(t)\le N_0(Mt)$。独立的是抽出的种子；$\ell_n$ 可以取决于过去，原时钟的等待不必独立。

</div>

## 第十三章

<div data-mb-solution="ch13-ex01-answer" data-mb-for="ch13-ex01">

**练习 13.1 解答。** $m=0.4/0.5=0.8$，故一棵簇包括根在内的期望大小为 $1/(1-m)=5$，总平均强度为 $\nu/(1-m)=10$。任一有界正长度区间，背景期望计数与总期望计数的比是 $\nu/\overline\lambda=2/10=1/5$。这个比例是期望计数的比，不是任意一个小窗口内实测比例必须等于五分之一。

</div>

<div data-mb-solution="ch13-ex02-answer" data-mb-for="ch13-ex02">

**练习 13.2 解答。** 令 $Z_j$ 数到第 $j$ 代（含根），记均值、方差为 $A_j,V_j$。直接后继数 $J\sim\operatorname{Pois}(m)$，后继各自的截断簇独立，于是
$$
Z_{j+1}\ \overset d=1+\sum_{i=1}^J Z_{j,i},\quad
A_{j+1}=1+mA_j,\quad V_{j+1}=mV_j+mA_j^2 .
$$
从 $A_0=1,V_0=0$ 得 $A_j\le(1-m)^{-1}$、$V_j\le m/(1-m)^3$。因此 $Z_j$ 在同一棵树上单调增加，二阶矩一致有界，单调收敛得总 $Z$ 二阶矩有限。取极限后，由 $\mathbb EZ=(1-m)^{-1}$，解
$V=mV+m/(1-m)^2$ 得 $V=m/(1-m)^3$。若一开始不证有限，递推对 $+\infty$ 仍可能形式成立，却不能用减法解出一个有限方差。

</div>

<div data-mb-solution="ch13-ex03-answer" data-mb-for="ch13-ex03">

**练习 13.3 解答。** 稳态率为 $3\cdot2/(2-1)=6$；空历史的启动率为 $\ell(t)=6-3e^{-t}$。积分给
$$
\mathbb E N([0,t])=\int_0^t(6-3e^{-s})\,ds=6t-3(1-e^{-t}).
$$
稳态在该窗口的平均计数是 $6t$，高出 $3(1-e^{-t})$。随窗变长，平均速率趋向同一个值，但启动时缺失的期望总量没有立刻补回去。

</div>

<div data-mb-solution="ch13-ex04-answer" data-mb-for="ch13-ex04">

**练习 13.4 解答。** 第一代的期望密度为 $g$；若一代密度为 $g^{*j}$，对每个父点的延迟再卷积一次 $g$，得到 $g^{*(j+1)}$，因为期望计数可以按先父后子求和。对指数核，
$$
g^{*j}(u)=a^j e^{-\beta u}\frac{u^{j-1}}{(j-1)!},\qquad u>0.
$$
归纳时指数因子出积分，剩下 $\int_0^u v^{j-1}/(j-1)!\,dv=u^j/j!$。对 $j\ge1$ 求和得 $ae^{-(\beta-a)u}$，积分为 $a/(\beta-a)=m/(1-m)$，与整簇期望减去根的一致。

</div>

<div data-mb-solution="ch13-ex05-answer" data-mb-for="ch13-ex05">

**练习 13.5 解答。** 设平稳平均强度为有限数 $r$，则平稳性给 $\mathbb EN(ds)=r\,ds$。对强度方程取期望并用非负换序，得到 $r=\nu+mr$，其中 $m=\int_0^\infty g$。因 $\nu>0$，$r$ 必正；若有限的 $m\ge1$，右侧严格大于 $r$。若 $m=\infty$，右侧也发散。因此所假定的有限强度平稳模型不存在。这个等式用到了两侧整条时间轴上的平稳性；从空历史启动的初始值问题没有这个平衡式，不能由此排除非平稳模型。

</div>
