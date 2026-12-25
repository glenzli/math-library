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

<div data-mb-solution="ch12-ex06-answer" data-mb-for="ch12-ex06">

**练习 12.6 解答。** 令 $P_c(t)$ 计数截至 $t$ 的所有固定条带候选，故 $N(0,t]=\min\{P_c(t),2\}$。在第二次候选到达前及该次到达时，接受规则仍打开，所以 $\lambda_t=c\mathbf1_{\{t\le V_2\}}$。它是由候选历史决定的适应左连续过程，故可预测。引理 12.3 及命题 12.2 给出补偿鞅
$$
M_t=N(0,t]-c(t\wedge V_2).
$$
从实际计数的尾和求期望，只需计算至少一次和至少两次：
$$
\mathbb E N(0,t]
=\mathbb P(P_c(t)\ge1)+\mathbb P(P_c(t)\ge2)
=2-(2+ct)e^{-ct}.
$$
而 $V_2>u$ 恰是 $P_c(u)\le1$，概率为 $e^{-cu}(1+cu)$。故补偿的期望是 $\int_0^t c e^{-cu}(1+cu)\,du$，积分同样给出 $2-(2+ct)e^{-ct}$。第二次条带到达几乎必然有限，所以条件于 $V_2$ 后，全程总记录数恒为二。以 $cV_2$ 作均值的泊松分布仍有正概率取零，不能描述这个条件计数。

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

## 第十四章　一串跟随的到达怎样改写波动频谱

<div data-mb-solution="ch14-ex01-answer" data-mb-for="ch14-ex01">

**练习 14.1 解。** 无直接后继时 $\mathcal C=\{0\}$，故 $F_{\mathcal C}=f,H_{\mathcal C}=h$。式（14.1）变为 $\mathbb E X_f X_h=\nu\int f(s)h(s)\,ds$；其 Fourier 表示对应常数谱 $S(\omega)=\nu$。若 $f,h$ 为不相交窗口的指示函数，乘积为零，协方差亦为零。在本例中计数本就是泊松过程，还可由不交集合的独立计数得到更强的独立性。

</div>

<div data-mb-solution="ch14-ex02-answer" data-mb-for="ch14-ex02">

**练习 14.2 解。** $\int_0^\infty m\beta e^{-\beta t}dt=m$，所以 $\bar\lambda=\nu/(1-m)$、$S(0)=\nu/(1-m)^3$，二者都不随 $\beta$ 变。指数核在式（14.3）中的 $a=m\beta$，故衰减参数 $c=(1-m)\beta$，衰减时间为 $1/[(1-m)\beta]$。增大 $\beta$ 使连续部分在较短的差值上就衰减；其零差值附近的幅度相应增加，连续部分的总质量却由零频值固定。

</div>

<div data-mb-solution="ch14-ex03-answer" data-mb-for="ch14-ex03">

**练习 14.3 解。** 振幅为 $Z(\omega)=1+e^{i\omega D}$，故谱为 $\nu|Z|^2=2\nu(1+\cos(\omega D))$。平方将两个同点差值、一个 $D$ 和一个 $-D$ 计入，所以协方差差值测度为
$$
\nu(2\delta_0+\delta_D+\delta_{-D}).
$$
例如展开式（14.1）的 $(f(s)+f(s+D))(\overline{h(s)}+\overline{h(s+D)})$，改换积分变量即得到这四项。虽然在 $\omega=(2j+1)\pi/D$ 处谱可正好为零，零频仍为 $4\nu$，即该测度的总质量。

</div>

<div data-mb-solution="ch14-ex04-answer" data-mb-for="ch14-ex04">

**练习 14.4 解。** $m=1/2$，所以 $\bar\lambda=6$，$S(0)=3/(1/2)^3=24$；从分式 $S(\omega)=6(4+\omega^2)/(1+\omega^2)$ 读出高频趋于 $6$。$c=1$，$A=6\cdot1\cdot(4-1)/(2\cdot1)=9$。于是差值测度是 $6\delta_0+9e^{-|u|}du$，总质量 $6+18=24$，正与零频相等。

</div>

<div data-mb-solution="ch14-ex05-answer" data-mb-for="ch14-ex05">

**练习 14.5 解。** 写 $\mu_Y=\mathbb EY_1$、$v_Y=\mathbb E|Y_1-\mu_Y|^2$。给定 $K$ 后，和的条件均值为 $K\mu_Y$，条件方差为 $Kv_Y$（独立的中心化标记间交叉内积期望为零）。复变量也有总方差分解，因为“减去条件均值”的余项与条件均值在 $L^2$ 中正交。因此总方差为 $mv_Y+\operatorname{Var}(K)|\mu_Y|^2=m(v_Y+|\mu_Y|^2)=m\mathbb E|Y_1|^2$。只写 $mv_Y$ 会漏掉泊松个数本身波动对非零均值标记的贡献。

</div>

## 第十五章　读数窗口拉长后，计数还能按平方根计算吗

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

**练习 15.1 解。** $\bar\lambda=2/(1-1/2)=4$，故平均是 $4T$。式（15.1）给方差除以 $T$ 的极限 $2/(1/2)^3=16$。等均值 Poisson 计数方差为 $4T$，所以长窗方差膨胀因子为 $16/4=4$；相对标准差则只放大到 $2$ 倍。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

**练习 15.2 解。** 式（14.3）的同点项贡献 $\bar\lambda T$；差值为 $u$ 的两个窗口的交叠长度为 $(T-|u|)_+$，所以连续项贡献 $2A\int_0^T(T-u)e^{-cu}du$。积分得
$$
\operatorname{Var}(N_T)=
\left(\bar\lambda+\frac{2A}{c}\right)T-\frac{2A}{c^2}(1-e^{-cT}).
$$
由于 $c=\beta-a$ 且 $2A/c=\bar\lambda(\beta^2-c^2)/c^2$，线性主项系数为 $\bar\lambda\beta^2/c^2=\nu/(1-m)^3$。从实际方差减去这个线性主项，极限为 $-2A/c^2$；有限窗截去了部分跨窗口的同簇点对。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

**练习 15.3 解。** $\int_0^\infty\alpha(1+t)^{-1-\alpha}\,dt=1$，所以直接后继的期望数为 $m$。条件于直接后继个数为正，任取一位直接后继的无序延迟，其密度为 $g(t)/m$，尾概率为 $(1+t)^{-\alpha}$。尾积分发散，因为 $0<\alpha<1$。不过分枝的总人数二阶矩仍为 $(1-m)^{-3}$，因此中心是 $\bar\lambda T=\nu T/(1-m)$，式（15.2）中的方差为 $\nu/(1-m)^3$。方差证明使用 $(T-|u-v|)_+/T\le1$ 后以 $J^2$ 做支配，中心极限定理的余项也只用到 $J^2$ 可积；两处均不需要延迟的平均值。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

**练习 15.4 解。** $\mathbb E N_T/T=\bar\lambda$，而式（15.1）给 $\operatorname{Var}(N_T/T)\le\nu\mathbb E J^2/T$，故有 $L^2$ 收敛。固定 $r>1$，在 $T=r^n$ 上方差界对 $n$ 可求和，由 Chebyshev 和 Borel–Cantelli 得几乎必然收敛。若 $r^n\le T<r^{n+1}$，则
$$
\frac{N_{r^n}}{r^{n+1}}\le \frac{N_T}{T}\le\frac{N_{r^{n+1}}}{r^n}.
$$
于是全体实数时刻的下、上极限在 $\bar\lambda/r,\bar\lambda r$ 之间。对一列可数的 $r>1$ 降到 $1$，在共同全测事件上夹住，就得任意 $T\to\infty$ 的几乎必然极限。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

**练习 15.5 解。** 每个窗口的均值都是 $\bar\lambda T$，相减后取消。推论 15.3 给出两个中心化并按 $\sqrt T$ 缩放的量联合趋于独立的 $N(0,\sigma^2)$，故差趋于 $N(0,2\sigma^2)$。有限 $T$ 时，协方差是 $\nu\,\mathbb E\sum_{u,v\in\mathcal C}|((0,T]-u)\cap((T,2T]-v)|$，为非负。若 $g$ 在 $(0,2T)$ 有正质量，即使只取根和一位直接后继，也以正概率产生正交叠长度，因此两个数的协方差严格正，不能独立；在任意核下也不应为了得到渐近独立而预先假设有限窗独立。

</div>

## 第十六章

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

**练习 16.1 解。** 一张贴纸的长度为二，故起点覆盖概率是 $1-e^{-2}$。长度三的窗口与反射标记做 Minkowski 和，长度为 $3+2=5$，所以整段没有任何覆盖的概率是 $e^{-5}$。一维闭球 $[-s,s]$ 与标记做和后长 $2(s+1)$；除去起点未覆盖的概率 $e^{-2}$，得到 $\Pr(D>s\mid D>0)=e^{-2s}$。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

**练习 16.2 解。** 半径 $s$ 的测试圆盘与标记相加后半径为 $r+s$，所以
$$
\Pr(D>s\mid D>0)=e^{-\lambda\pi((r+s)^2-r^2)} .
$$
若 $T$ 是最近中心的距离，起点未覆盖等价于 $T>r$。在此条件下，$T$ 的右尾在 $s\le r$ 时为一，在 $s>r$ 时为 $e^{-\lambda\pi(s^2-r^2)}$。两种距离以 $D=T-r$ 连接，而不是同一个变量。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

**练习 16.3 解。** 两种标记的平均长度都是四，所以单点覆盖概率同为 $1-e^{-4\lambda}$。固定半长二的区间长度为四，移动五后不相交，故第一种 $c(5)=0$，协方差为零。第二种只有半长三时会相交，交叠长 $6-5=1$，发生概率一半，故 $c(5)=1/2$，协方差为 $e^{-8\lambda}(e^{\lambda/2}-1)$。两份地图可以有同样的覆盖比例，却有不同的空间成团程度。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

**练习 16.4 解。** $h=0$ 时标记和自己相交，$c(0)=m$，所以
$$
C(0)=e^{-2\lambda m}(e^{\lambda m}-1)
=e^{-\lambda m}(1-e^{-\lambda m}).
$$
因为 $p=1-e^{-\lambda m}$，这正是 $p(1-p)$，与单个覆盖指示的 Bernoulli 方差一致。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

**练习 16.5 解。** 任一点的覆盖只依赖其半径 $R_0$ 球里的中心和标记；两组分别取这些球的并集，跨组距离条件使两个并集不相交。标记泊松过程在这两个空间区域的限制相互独立，因此两组覆盖向量独立。只看跨组的成对协方差通常不够：例如公平独立符号 $U,V$ 与乘积 $UV$，$UV$ 分别与 $U$、$V$ 独立，但绝不与整对 $(U,V)$ 独立。此处真正用的是可分开的泊松信息，而不是两点协方差恰好为零。

</div>

## 第十七章

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

**练习 17.1 解。** 标记全长二，$m=2$，交叠函数是 $(2-|h|)_+$。因此
$$
\Gamma=2e^{-4}\int_0^2(e^{2-h}-1)\,dh=2e^{-4}(e^2-3).
$$
单点方差等于 $C(0)=e^{-2}(1-e^{-2})$。前一个量把所有分离距离的协方差积分，后一个只对应零距离，它们不是同一种方差。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

**练习 17.2 解。** 各坐标方向的重叠长度是 $(L-|h_j|)_+$，故相交体积是它们的乘积。$C(h)$ 非负且只在 $\|h\|\le2R_0$ 内可能非零。在这个支撑内令 $a_j=|h_j|/L\in[0,1)$，则
$$
0\le1-\prod_j(1-a_j)\le\sum_j a_j .
$$
可逐个乘入因子归纳上界。把两边乘 $C(h)$ 并积分，利用命题 17.1 的归一化方差公式，正好得到所求的有限窗口误差。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

**练习 17.3 解。** 记 $b=\lfloor L^{1/4}\rfloor$，每方向排 $k=\lfloor L/(b+g)\rfloor$ 块，保留体积比例 $(kb/L)^d$。一维未保留比例满足 $1-kb/L\le g/(b+g)+b/L$；乘到 $d$ 维后，遗漏比例最多是这个量的 $d$ 倍，随 $L$ 趋零。单块中心化积分绝对值至多为 $b^d$，乘 $L^{-d/2}$ 后至多为 $L^{-d/4}$，故每个独立块在极限中都没有支配地位。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

**练习 17.4 解。** 解得 $\lambda=g(p)=-\log(1-p)/m$，在 $p<1$ 处 $g'(p)=1/[m(1-p)]$。所以 $L^{d/2}(\widehat\lambda-\lambda)$ 的极限方差是 $\Gamma[g'(p)]^2=\Gamma/[m^2(1-p)^2]$。若 $m$ 未知，公式只能由单点覆盖概率恢复 $\lambda m=-\log(1-p)$，比如让 $\lambda$ 加倍、$m$ 减半，仅在这个单点概率上仍不可区分。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

**练习 17.5 解。** 互为平移的窗口由平稳性给相同方差；距离条件使影响它们的中心邻域不相交，两窗覆盖率独立。于是两者平均的方差等于单窗方差的 $1/2$。若共边，边界两侧位置可能被相同标记覆盖，影响中心邻域重叠，平均的方差还含两个窗口覆盖率的协方差项，不能先验删掉。

</div>

## 第十八章

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

**18.1。** 已知点 $1$ 出现时，更新给 $1/2-(1/4)^2/(1/2)=3/8$。已知它未出现时给 $1/2+(1/4)^2/(1/2)=5/8$。两点同时出现的概率是 $\det K=1/4-1/16=3/16$，除以点 $1$ 的出现率 $1/2$，确得 $3/8$。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

**18.2。** 混合观测的坐标集 $S$ 完全位于 $E_1$，所以 $K_{E_2,S}=0=K_{S,E_2}$。定理 18.4 中对剩余核所作的修正在 $E_2$ 主子块上为零，故该块仍是 $K_{E_2}$。通过命题 18.1 把条件子集限制到 $E_2$ 后，仍有原来所有包含概率；容斥说明完整分布也不改变。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

**18.3。** 由于 $K_{13}=0$，先排除 $3$ 后，点 $1$ 的对角元仍为 $1/2$，$1,2$ 的耦合仍为 $1/4$；点 $2$ 对角元升为 $1/2+1/32=17/32$。再包含点 $1$ 时，减 $(1/4)^2/(1/2)=1/8$，得到 $13/32$。未改变第二步除数的正是耦合 $K_{13}=0$；一般不能直接沿用原核的除数。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

**18.4。** 代入单点更新，负修正乘 $p$ 后为 $-kk^\top$，正修正乘 $1-p$ 后为 $kk^\top$，两者抵消。但任意混合没有这个结论：令一个过程总取 $\{1,2\}$（核 $I$），另一个总取空集（核 $0$），各以概率一半选择。平均核 $I/2$ 的两个点独立且同时出现率为 $1/4$，而实际混合的同时出现率为 $1/2$。这例中甚至不存在实对称 DPP 核来表示混合，因为两个对角元为 $1/2$ 时，二阶主子式至多 $1/4$。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

**18.5。** 两点均出现的概率是 $\det K=0$，不能以此作条件。只看点 $1$，$p=k=1/2$，故条件于它留下，点 $2$ 概率为 $1/2-(1/2)^2/(1/2)=0$；条件于它未留下，点 $2$ 概率为 $1/2+(1/2)^2/(1/2)=1$。也可以用 $K$ 是秩一投影，因而总点数恰为一来核对。

</div>

## 第十九章

<div data-mb-solution="ch19-ex01-answer" data-mb-for="ch19-ex01">

**19.1。** 初始秩为一，因此位置概率为 $u(e)^2$，即 $4/9,4/9,1/9$。选中任一位置后，$P\mathbf e=u(e)u$，秩一修正为 $u(e)^2uu^\top/u(e)^2=P$，剩余投影为零，算法停止。

</div>

<div data-mb-solution="ch19-ex02-answer" data-mb-for="ch19-ex02">

**19.2。** 总点数为二，任取同一块内两个位置时，其二阶主子式都是零，故两块各出一个。跨两块的二阶子式是两个单点对角元之积，所以联合概率因子化。将第一块的位置记为 $1,2$，第二块记为 $3,4$，则四个结果 $\{1,3\},\{1,4\},\{2,3\},\{2,4\}$ 的概率依次为 $1/10,2/5,1/10,2/5$。

</div>

<div data-mb-solution="ch19-ex03-answer" data-mb-for="ch19-ex03">

**19.3。** 补集为秩一核 $vv^\top$，漏掉的每个位置概率均为 $1/4$；故指定三个不同位置的无序结果概率为 $1/4$。每种次序等可能，所以 $(2,4,1)$ 概率为 $1/(4\cdot3!)=1/24$。首两步选择 $2,4$ 时，第三步可为 $1$ 或 $3$，概率相加为 $1/12$。也可由两点包含概率 $\det P_{\{2,4\}}=1/2$ 再除以 $3\cdot2$ 核对。

</div>

<div data-mb-solution="ch19-ex04-answer" data-mb-for="ch19-ex04">

**19.4。** 第一个方向必取，第二个以概率 $1/2$ 取。若二者都取，核变为 $I$，必取 $\{1,2\}$；若只取第一个，投影秩一，在两个位置均匀抽一个。故空集概率为零，$\{1\}$、$\{2\}$ 各为 $1/4$，$\{1,2\}$ 为 $1/2$。单点概率为 $3/4$，协方差为 $1/2-(3/4)^2=-1/16$，也就是 $-K_{12}^2$，因为 $K_{12}=1/4$。

</div>

<div data-mb-solution="ch19-ex05-answer" data-mb-for="ch19-ex05">

**19.5。** 令 $w_j=\kappa_j/(1-\kappa_j)$。未条件的方向概率为 $\prod_{j\in J}\kappa_j\prod_{j\notin J}(1-\kappa_j)=\bigl(\prod_j(1-\kappa_j)\bigr)\prod_{j\in J}w_j$。点数恒等于 $|J|$，故给定点数 $r$ 后只有 $|J|=r$ 的集合可能，其概率为
$$
\frac{\prod_{j\in J}w_j}{\displaystyle\sum_{|L|=r}\prod_{j\in L}w_j}.
$$
当 $0<r<n$ 时，每个方向的条件保留概率严格在零和一之间；若还独立，总数的方差就等于若干严格正的 Bernoulli 方差之和，不会恒为零。这和已固定总数矛盾。在 $r=0,n$ 时则都已确定，不需要随机数。

</div>

## 第二十章

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

**练习 20.1 解答。** 用 $(\eta,\eta_t)=(U+V,U+W)$ 的联合表示。$V$ 和 $W$ 分别独立于对方读数，故协方差等于 $\operatorname{Cov}(U(A),U(B))$。将 $A,B$ 各剔除交集，三个剩下的计数彼此独立，协方差就是交集的方差 $p\mu(A\cap B)$。这同时说明无交集时协方差为零，且在同一区域里相关的贡献随保存率衰减。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

**练习 20.2 解答。** 给定原有 $n$ 点，保留点数为 $\operatorname{Binomial}(n,p)$，新增点数独立且为 $\operatorname{Poisson}((1-p)\lambda)$。两者的概率生成函数相乘得 $P_tF(n)=(1-p+pu)^n\exp[(1-p)\lambda(u-1)]$。在 $t=0$ 有 $p=1,p'=-1$，求导得 $u^n[n(1-u)/u+\lambda(u-1)]$。把 $F(n+1)-F(n)$、$F(n-1)-F(n)$ 代入 (20.3) 也是这个结果，$n=0$ 时删点项为零。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

**练习 20.3 解答。** $F^2=1$，而 $\mathbb EF=\exp(\lambda(-1-1))=e^{-2\lambda}$。故方差是 $1-e^{-4\lambda}$。在任意位置添一个点都会反转符号，$D_xF=-2F$，能量是 $4\lambda$。对 $\lambda>0$，$1-e^{-4\lambda}<4\lambda$，严格小于上界。若 $\lambda=0$，图恒空，两边归零。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

**练习 20.4 解答。** 更新后为空当且仅当老点全部未保留、补进的背景也为空。因此 $P_tF(\zeta)=(1-p)^{\zeta(E)}e^{-(1-p)\lambda}$，$n=0$ 时约定零次幂为一。添一个点相当于多乘 $1-p$，故 $D_xP_tF=-pP_tF$；而 $D_xF=-F$，所以等于 $pP_tD_xF$。影响的绝对值至多 $p$，因为这一额外点只有被保留时才会改变输出，而 $p=e^{-t}$ 逐渐变小。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

**练习 20.5 解答。** 在一个位置只有添点选择 $\lambda$，有 $n$ 份旧点可分别删去，所以 $LF(n)=\lambda[F(n+1)-F(n)]+n[F(n-1)-F(n)]$，$n=0$ 时省略末项。于是 $L(n)=\lambda-n$，而 $L[n(n-1)]=2\lambda n-2n(n-1)$。即便这 $n$ 份点重叠在同一位置，它们也是稀释时的 $n$ 次独立选择；短时间内发生一次删点的概率首项为 $nh$，不是 $h$。

</div>

## 第二十一章

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

**练习 21.1 解答。** 三阶是 $6[z^3]e^{-\lambda z}(1+z)^N=(N)_3-3\lambda(N)_2+3\lambda^2N-\lambda^3$，其中 $(N)_j$ 为下降阶乘。由 $(N+1)_j-(N)_j=j(N)_{j-1}$，添点差为 $3[(N)_2-2\lambda N+\lambda^2]$，正好是二阶项的三倍。方差为 $3!\lambda^3=6\lambda^3$，能量由 (21.4) 为 $18\lambda^3$；也可用添点差的平方期望 $9\cdot 2\lambda^2$ 再乘 $\lambda$ 得到。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

**练习 21.2 解答。** 令 $f=\mathbf1_A,g=\mathbf1_B$。区域不交，$\mathcal E_{zf+wg}=\mathcal E_{zf}\mathcal E_{wg}$，取 $zw$ 的系数得 $I_2((f\otimes g+g\otimes f)/2)=(N_A-\alpha)(N_B-\beta)$。两项张量内积为零，故核平方范数是 $\alpha\beta/2$，方差 $\alpha\beta$，能量 $2\alpha\beta$。若有正强度的重叠，两计数共享一份泊松成分，乘积期望是 $\mu(A\cap B)>0$，已不可能只有二阶。更细看，$\mathcal E_{zf}\mathcal E_{wg}=\exp(zw\langle f,g\rangle)\mathcal E_{zf+wg+zwfg}$；提取同一系数可见还多出常数和 $I_1(fg)$。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

**练习 21.3 解答。** $\mathbb EF=\lambda^2$，故 $F-\lambda^2=[N(N-1)-2\lambda N+\lambda^2]+2\lambda(N-\lambda)$。二者的方差依次为 $2\lambda^2,4\lambda^3$，相加给总方差 $2\lambda^2+4\lambda^3$；能量为 $4\lambda^2+4\lambda^3$，因为只给二阶贡献乘二。直接看，添点使 $F$ 增加 $2N$，能量是 $\lambda\,4\mathbb E N^2=4\lambda(\lambda+\lambda^2)$，相符。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

**练习 21.4 解答。** 只剩 $n\ge2$ 的项。(21.3) 给 $\|P_tF\|_2^2=\sum_{n\ge2}e^{-2nt}n!\|f_n\|_2^2\le e^{-4t}\|F\|_2^2$，开根即得 $e^{-2t}$。在 $t>0$ 且 $F\ne0$ 时，等号恰要求高于二阶的核皆为零。若 $\lambda>0$，例 21.4 的纯二阶统计量便非零且取等；若 $t=0$ 无阶数限制。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

**练习 21.5 解答。** 设两阶方差贡献为 $v_1,v_2$。正交性给 $\operatorname{Var}F=v_1+v_2$、$\operatorname{Var}P_tF=e^{-2t}v_1+e^{-4t}v_2$；添点能量是 $D=v_1+2v_2$。由两条线性等式解得 $v_1=2v-D,\ v_2=D-v$；其非负性要求 $v\le D\le2v$。如果未先排除更高阶，只有两个读数一般不能唯一确定全部贡献。

</div>

## 第二十二章

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

记 $L=|W|$。Poisson 参考计数的概率为 $e^{-L}L^n/n!$，乘 $z^n$ 后求和给 $Z=e^{(z-1)L}$。除以 $Z$ 后，计数概率化成 $e^{-zL}(zL)^n/n!$，即 $\operatorname{Poisson}(zL)$。给定点数时权重不看位置，位置仍是窗内独立均匀的样本（把顺序去掉作为点图）。加一点时仅多一个 $z$，故 $\gamma=z$ 几乎处处，和普通的强度都相同。这正是强度为 $z$ 的 Poisson 图。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

允许的未归一配置计数权重比为空图 $1$ 对一个点 $z|W|=6$。所以点数的期望就是有一点的概率 $6/7$。这一个点给定存在时在体积二的窗口内均匀，普通强度为 $(6/7)/2=3/7$。已有一个点时再加任何异址点会违规，故此时的加点强度为零；普通强度非零是因为空图仍有 $1/7$ 的概率。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

单点插入时每个近邻给代价 $b$，三个近邻时强度为 $z e^{-3b}$。设 $x,y$ 在原有图上的近邻数为 $k_x,k_y$，并写 $a=\mathbf1_{\{\|x-y\|\le h\}}$。先加 $x$ 再加 $y$ 的乘积是
$$
(z e^{-b k_x})(z e^{-b(k_y+a)})=z^2 e^{-b(k_x+k_y+a)}.
$$
顺序反过来，$a$ 改在 $x$ 的第二步近邻中出现，和不变。新点两者之间的点对只应计一次，不应先在两步骤都预先算进去。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

当 $N\ge m$ 时，$N(N-1)\cdots(N-m+1)\ge m!$；不在该事件时乘积为零。取期望，应用 (22.5) 的阶乘矩上界后除以 $m!$ 得所求不等式。在 $z|W|=1/2,m=3$ 时是 $(1/2)^3/3!=1/48$。这是用一项非负统计量上界事件指示，若窗口最多容一个点，真实的三点尾概率其实为零；上界不反推一种具体计数分布。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

从空图起两处的第一步强度都为一。先加 $A$ 中的 $x$，再加 $B$ 中的 $y$，第二步强度仍是一，乘积一；先加 $y$ 再加 $x$，第二步得到 $2^1=2$，乘积二。若强度来自密度比，两次累计比值都必须是最后同一张点图的密度除以空图密度，违反 (22.3)。即使只要求几乎处处使用这些比值，两区域都有正体积，冲突也发生在正测度的 $A\times B$ 上，不能靠改一个孤立的例外点消除。

</div>

## 第二十三章

<div data-mb-solution="ch23-ex01-answer" data-mb-for="ch23-ex01">

(23.1) 是 $N\theta-Le^\theta$。当 $N>0$，导数 $N-Le^\theta$ 唯一变号于 $\theta=\log(N/L)$，二阶导数严格为负，因此 $\widehat\lambda=N/L$。当 $N=0$，目标 $-Le^\theta$ 随 $\theta$ 严格递减，在 $\theta\to-\infty$ 时趋向上确界零，没有有限最大点。若允许强度在闭区间边界取零，该边界强度正好解释空图；在对数参数中它不由有限实数表示。

</div>

<div data-mb-solution="ch23-ex02-answer" data-mb-for="ch23-ex02">

第一坐标每条实测给一，和为 $N$。第二坐标对每条实测先去掉自身再数近邻；每个无序近邻点对各以两个端点贡献一次，和为 $2A_h$。所以
$$
U_{\rm P}=
\begin{pmatrix}
N-\int_W\gamma_\theta(u,\eta)\,du\\
2A_h(\eta)-\int_W\gamma_\theta(u,\eta)n_h(u,\eta)\,du
\end{pmatrix}.
$$
虚拟插入的近邻数是对完整的原图计算的；实际端点求和与空位积分使用不同的配置正是 GNZ 两侧的约定。

</div>

<div data-mb-solution="ch23-ex03-answer" data-mb-for="ch23-ex03">

若在允许插入的窗内，至少两个不同的近邻数 $k_1,k_2$ 分别在正 $\gamma_\theta\,du$ 测度的区域出现，则同时令 $v_1+k_1v_2=0$、$v_1+k_2v_2=0$ 只能得到零向量。由定理 23.2，Hessian 严格负定。若近邻数几乎处处恒为 $k$，向量 $v=(-k,1)^{\mathsf T}$ 非零但 $v^{\mathsf T}(1,k)=0$，故其二次型为零。这表示这张图的窗口积分只看到截距与相互作用的某个组合，不表示另一张图上也必然失去相同方向。

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

把 $p=\lambda/(\lambda+\rho)$ 当参数，目标是 $N\log p+D\log(1-p)$。两计数均正使唯一最大点在 $p=N/(N+D)$；回到强度得 $\widehat\lambda=\rho N/D$。伪似然结果是 $N/|W|$，二者在 $D=\rho|W|$ 时相同，即虚拟点数恰好等于其名义期望。在通常的 Poisson 虚拟样本中，实际的 $D$ 会波动；这正是用虚拟点近似固定积分多出来的一层随机性。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

设 $D\sim\operatorname{Poisson}(m)$ 为虚拟点数。由 (23.4) 得
$$
U_{\rm L}=\frac{2m-3D}{m+3},\qquad
\mathbb E(U_{\rm L}\mid\eta)=-\frac{m}{m+3},
\qquad
\operatorname{Var}(U_{\rm L}\mid\eta)=\frac{9m}{(m+3)^2}.
$$
固定图上的伪得分是 $2-\int_W3\,du=-1$。均值与它相差 $3/(m+3)$，方差也趋于零，故本例直接给出条件均方收敛。固定 $m$ 时对虚拟点而言仍有一个近似误差；说真参数处联合得分无偏，是对实际图也取平均的另一条结论。

</div>

## 第二十四章

[返回本章](24_poisson_close_pair_insertion_and_stein_bound.md)

<div data-mb-solution="ch24-ex01-answer" data-mb-for="ch24-ex01">

$V=100$、$s=\pi/400$，故 $m=\lambda^2 Vs/2=\pi/2$，$2\lambda s=\pi/100$。方差为 $(\pi/2)(1+\pi/100)$，而总变差上界为 $(\pi/2)(\pi/100)=\pi^2/200$。后一个数在本模型里也恰等于方差的超额，但作为总变差上界，控制的是任意事件的概率差。

</div>

<div data-mb-solution="ch24-ex02-answer" data-mb-for="ch24-ex02">

两半径 $r$ 的邻域各长 $2r$，交集长 $2r-u$，对称差长 $2u$（$r<L/4$ 排除了绕圆另一侧的重叠）。设 $A$ 是对称差中的原图点数，$B$ 是交集中的数，则条件于插入位置，$A\sim\operatorname{Pois}(2\lambda u)$、$B\sim\operatorname{Pois}(\lambda(2r-u))$，由不交区域而独立。额外边数是 $A+2B$，条件均值 $4\lambda r$，方差 $2\lambda u+4\lambda(2r-u)=\lambda(8r-2u)$。不能把两个邻域的计数误认为独立而少算共享近邻。

</div>

<div data-mb-solution="ch24-ex03-answer" data-mb-for="ch24-ex03">

令
$$
 r_L=\left(\frac{2m_0}{\lambda^2 v_d L^d}\right)^{1/d}.
$$
则 $s=2m_0/(\lambda^2 L^d)$，总变差界 $2m_0\lambda s=4m_0^2/(\lambda L^d)$。它不超过 $1/100$ 的充分条件是 $L^d\ge400m_0^2/\lambda$。此外为使用普通欧氏球的体积公式，半径还必须满足 $r_L<L/2$，等价于 $L^{2d}>2^{d+1}m_0/(\lambda^2v_d)$；两项都核对后这些有限窗公式才可直接用。

</div>

<div data-mb-solution="ch24-ex04-answer" data-mb-for="ch24-ex04">

对 $x\in[r,L-r]$，候选第二端的长为 $2r$；两端被剪去的面积各为 $r^2/2$（以首端位置积分）。所以有序有效对的 Lebesgue 体积为 $2Lr-r^2$，均值 $m=\lambda^2(Lr-r^2/2)$。插入位置应在满足 $|x-y|\le r$ 的有序位置对上联合均匀；首端边缘密度与其被截断的邻域长度成正比，不能仍用全窗均匀。每个新端的平均新增旧邻边最多 $2\lambda r$，故同样的 Stein 比较给 $d_{\rm TV}\le4m\lambda r$。这里用的是线段的精确均值，不是环面均值。

</div>

<div data-mb-solution="ch24-ex05-answer" data-mb-for="ch24-ex05">

设 $p=\Pr(W>0)$。条件非空的均值是 $m/p$，大小偏置的均值是 $E W^2/m$。由 Cauchy–Schwarz，$(EW)^2=(E[W1_{\{W>0\}}])^2\le p E W^2$，得大小偏置的均值至少同样大；等号要求 $W$ 在 $\{W>0\}$ 上恒定。这里恰有两个点且两点距离小于 $r$ 的事件概率为正，产生 $W=1$；恰有三个点且都在一只半径小于 $r/2$ 的球中也有正概率，产生 $W=3$。所以不恒定，比较严格。

</div>

## 第二十五章

[返回本章](25_shortest_distances_and_poisson_order_limits.md)

<div data-mb-solution="ch25-ex01-answer" data-mb-for="ch25-ex01">

$d=2$、$v_2=\pi$、$V=L^2$，所以缩放因子是 $\lambda L\sqrt{\pi/2}$。缩放后的极限尾概率为 $e^{-z^2}$，中位数满足 $e^{-z^2}=1/2$，即 $\sqrt{\log2}$。因为极限分布在中位数两侧连续且严格单调，任取稍小或稍大的固定 $z$，相应分布函数会终究落在 $1/2$ 的两侧，将任意中位数夹在其中。因此实际最短边中位数为 $\sqrt{2\log2/\pi}/(\lambda L)$ 乘 $1+o(1)$。

</div>

<div data-mb-solution="ch25-ex02-answer" data-mb-for="ch25-ex02">

所问同 $(0,1]$ 恰有一条边且 $(1,2]$ 没有边。联合极限为两个独立参数一的 Poisson 计数，故极限概率是 $e^{-1}\cdot e^{-1}=e^{-2}$。第三条缩放边超过 $u$ 等价于 $(0,u]$ 的计数至多二，由（25.2）得 $e^{-u}(1+u+u^2/2)$。

</div>

<div data-mb-solution="ch25-ex03-answer" data-mb-for="ch25-ex03">

三角形的 $v=3,c=1$，上界阶为 $V^{2-3}=V^{-1}$；四点单链则是 $v=4,c=1$，上界阶为 $V^{-2}$。在一维圆周固定根点，用其为原点写另外两个短边位移为 $y,z\in[-r,r]$。由 $r<L/4$，第三条边短等价于欧氏差 $|y-z|\le r$：回绕另一侧不会更近到 $r$ 内。正方形面积 $4r^2$，扣掉两个边长 $r$ 的直角三角形，得 $3r^2$。根点可遍历长度 $V=L$，有序三份积分为 $\lambda^3 V\,3r^2$；一个无序三角形对应六种顶点编号，故精确均值为 $\lambda^3 V r^2/2$。

</div>

<div data-mb-solution="ch25-ex04-answer" data-mb-for="ch25-ex04">

若刻度定义为 $J=c_LD^d$，只要区间右端对应半径小于 $L/2$，每个无序样本对落入长度刻度 $(a,b]$ 的概率是球壳体积除以环面体积，即 $v_d(b-a)/(c_L V)$。乘上 $\binom{N_L}2$，选
$$
 c_L=\frac{N_L(N_L-1)v_d}{2V}
$$
即可使均值恰为 $b-a$。它除以（25.1）的系数等于 $N_L(N_L-1)/(\lambda^2 V^2)\to1$。固定点数与随机点数可用不同的有限样本校准，但这里的极限相同。

</div>

<div data-mb-solution="ch25-ex05-answer" data-mb-for="ch25-ex05">

记实际均值 $m_L$。首端位置任意时球体积不超过环面的 $s$，在 $[r,L-r]^d$ 内时完整等于 $s$。因此 $m_0(1-2r/L)^d\le m_L\le m_0$，得到 $0\le(m_0-m_L)/m_0\le 2dr/L$（$2r/L\le1$）。固定 $m_0$ 使 $r^d$ 与 $L^{-d}$ 同阶，即 $r$ 与 $L^{-1}$ 同阶，边界项上界是 $O(L^{-2})$。插边的 Stein 证明在立方体仍成立，只把新点联合分布改为有效点对上的均匀律；两个新邻域体积均不超过 $s$，故使用实际均值 $m_L$ 时 Poisson 总变差界是 $O(L^{-d})$。这些只是误差上界；$d>2$ 时前一个上界可以比后一个下降得更慢，不能随意在很细的有限窗比较中把实际均值换成环面均值。

</div>

## 第二十六章

<div data-mb-solution="ch26-ex01-answer" data-mb-for="ch26-ex01">

初始每点以 $e^{-t}$ 的概率独立留到时刻 $t$。在时刻 $s\in[0,t]$ 到达的 Poisson 新点以 $e^{-(t-s)}$ 的概率存活，经独立稀释和时间叠加得到与初始余点独立的 Poisson 图，强度为 $z\int_0^t e^{-(t-s)}\,ds\,dx=z(1-e^{-t})\,dx$。若初始就是强度 $z$ 的 Poisson，初始余点也是 Poisson，强度 $ze^{-t}$；叠加后仍为强度 $z$，与 (26.1) 中的权重 $z^{|\eta|}$ 对应。

</div>

<div data-mb-solution="ch26-ex02-answer" data-mb-for="ch26-ex02">

空图以总速率 $z|\Lambda|$ 变为单点图，单点图以速率一变空。平衡流给占用概率 $z|\Lambda|/(1+z|\Lambda|)$。从空图接受的点在窗口里均匀，寿命与位置无关，所以稳态条件于占用的位置仍均匀。这也可从 (26.1) 在单点上的权重恒为 $z$ 直接读出。

</div>

<div data-mb-solution="ch26-ex03-answer" data-mb-for="ch26-ex03">

参考 Poisson 在两窗上的限制相互独立，权重在无跨窗相互作用时分解成 $w_1(\eta\cap\Lambda_1)w_2(\eta\cap\Lambda_2)$，归一化也随之分解。动态图在每窗只读本窗状态，Poisson 提议及寿命独立；确定性初图在两窗没有随机依赖，所以两窗动态独立。若初图随机且两部分相关，仅有独立提议不保证从起点开始两窗独立。

</div>

<div data-mb-solution="ch26-ex04-answer" data-mb-for="ch26-ex04">

$p_t'=2(1-p_t)-p_t=2-3p_t$，$p_0=0$，故 $p_t=(2/3)(1-e^{-3t})$，亦是该情形的平均点数。无排斥从空图出发平均点数为 $2(1-e^{-t})$；限制只接受空窗中的新点在公共提议下保证点集包含于无排斥情形。两者的平稳均值分别为 $2/3$ 与 $2$。

</div>

<div data-mb-solution="ch26-ex05-answer" data-mb-for="ch26-ex05">

加点只能在原图为空时把 $F$ 从一变成零，平方差积分为 $z|\Lambda|$，故期望是 $z|\Lambda| e^{-z|\Lambda|}$。在空态，生成算子给 $LF(\varnothing)=-z|\Lambda|$；有点时虽然可能跳到空态，乘上的 $F$ 已经为零。第二条路也得到同一个值。

</div>

## 第二十七章

<div data-mb-solution="ch27-ex01-answer" data-mb-for="ch27-ex01">

禁区在窗口内部最多长 $2/5$，且能达到（如中心在 $1/2$），故 $q=(3/2)(2/5)=3/5$。式 (27.3) 给 $d_{\rm TV}\le(3+3/2)e^{-(2/5)t}$。令此界不超过 $0.05$，得到 $t\ge(5/2)\log90$，约为 $11.25$ 个单位寿命时间。

</div>

<div data-mb-solution="ch27-ex02-answer" data-mb-for="ch27-ex02">

积分对每个位置都是 $V$，故 $q=zV>1$；耦合的充分条件失效。点数的一阶方程给 $p_t-p_*=(p_0-p_*)e^{-(1+zV)t}$，其中 $p_*=zV/(1+zV)$。从确定单点 $x$ 起步，该点未死的概率为 $e^{-t}$；余下占用态的位置均匀，因为它由某次空窗接受产生且寿命独立于位置。将初始点未死的质量换为同量均匀位置，只改变至多 $e^{-t}$ 的全变差；此后只剩空、占用的质量差 $|p_t-p_*|$。故全变差至多 $e^{-t}+|1-p_*|e^{-(1+zV)t}$，仍指数趋零。

</div>

<div data-mb-solution="ch27-ex03-answer" data-mb-for="ch27-ex03">

影响因子是 $(1-e^{-\beta})\mathbf1\{\|x\|\le R\}$，所以 $q\le z(1-e^{-\beta})v_R$；接近窗口边界实际积分可能更小。$\beta=\log2$ 给因子 $1/2$，完全禁止给因子一，在相同几何下前者恰为后者的半个积分及半个 $q$。这比较的是充分界使用的影响量，不是说真实混合速度精确加倍。

</div>

<div data-mb-solution="ch27-ex04-answer" data-mb-for="ch27-ex04">

无排斥时两图接收全部共同提议，所以不再产生差异。初始各差异点只有独立的单位速率死亡时钟，期望活到时刻 $t$ 的个数为 $e^{-t}D(\eta_0,\zeta_0)$。由于 $q=0$，这是 (27.2) 的等号情形。

</div>

<div data-mb-solution="ch27-ex05-answer" data-mb-for="ch27-ex05">

从空图的全变差界是 $2e^{-(3/4)t}$，故 $t\ge(4/3)\log200$ 即可。平稳时间平均的方差界正比于 $1/T$，所以把观察时长 $T$ 加倍就将该界减半。前者控制一个时刻的分布偏离稳态，后者控制已在稳态下整段相关读数的平均波动；一次长等待和一段长观测解决不同问题。

</div>


## 第二十八章

[返回本章](28_signed_nonlinear_hawkes_and_shared_poisson_clock.md)

<div data-mb-solution="ch28-ex01-answer" data-mb-for="ch28-ex01">

**解 28.1。** 正核的输入非负，故 $\lambda=b+\int h(t-s)N(ds)$ 恰是线性的。平稳计数的期望测度为 $\bar\lambda\,dt$，积分期望于是得到 $\bar\lambda=b+m\bar\lambda$，即 $b/(1-m)$。有饱和时响应不再和输入的线性和相等，期望也不能从内部直接取出；如果上限 $M<b/(1-m)$，等式甚至被 $\bar\lambda\le M$ 直接排除。

</div>

<div data-mb-solution="ch28-ex02-answer" data-mb-for="ch28-ex02">

**解 28.2。** 标签 $0<z\le2$ 的候选两份都接受，计数为 $\operatorname{Pois}(2T)$；标签 $2<z\le5$ 的候选仅第二份接受，计数为 $\operatorname{Pois}(3T)$。两个确定不交的区域中泊松计数独立。若强度随机且读取过去，当前的两个条带仍不重叠，故没有同时的共享与不一致计数，并有各自的可预测补偿（共享强度为 $\min(\lambda,\tilde\lambda)$，差异强度为 $|\lambda-\tilde\lambda|$）；整窗计数不保证是固定参数 Poisson 或相互独立，因为未来带高可由早段两种计数改变。

</div>

<div data-mb-solution="ch28-ex03-answer" data-mb-for="ch28-ex03">

**解 28.3。** 写 $u_j(t)=\mathbb E N_{t\wedge\tau_j}$。对停住的计数取期望，给 $u_j(t)\le At+B\int_0^t u_j(s)ds$，因为仍在开始到停住之间的强度被 $A+B N_{s\wedge\tau_j}$ 控制。若 $B>0$，标量比较给 $u_j(t)\le A(e^{Bt}-1)/B$；若 $B=0$，直接得 $At$。在 $\tau_j\le t$ 时已完成 $j$ 个点，故 $\Pr(\tau_j\le t)\le u_j(t)/j\to0$，从而任意固定有限 $t$ 前不会爆炸。用整数 $t$ 的可数并集覆盖所有有限时间。

</div>

<div data-mb-solution="ch28-ex04-answer" data-mb-for="ch28-ex04">

**解 28.4。** 由式 (28.4)，从第 4 轮之后所有相邻强度差的期望之和至多
$$
\sum_{k=4}^\infty e_k\le \frac{e_0m^4}{1-m}\le\frac{64}{1875}.
$$
三角不等式及 $L^1$ 极限给同一个 $\mathbb E|\lambda-\lambda^{(4)}|$ 上界。两份共用候选测度，所以五时间单位内不同点数期望最多 $5(64/1875)=64/375$；有任何不同的概率不大于此数。这个概率不是断言两份强度在每时每刻都靠得一样近。

</div>

<div data-mb-solution="ch28-ex05-answer" data-mb-for="ch28-ex05">

**解 28.5。** 正、负片的面积分别为 $A,-A$，净值为零，但 $\int|h|=2A$，因 $L=1$，有 $m=2A$。当 $A\ge1/2$，只说明定理 28.2 的这一项充分条件不成立；既没有证明饱和响应下不稳定，也没有给出其他稳定机制的判断。若直接用净值，不是对核与历史绝对差的有效上界。

</div>

## 第二十九章

[返回本章](29_nonlinear_hawkes_memory_resolvent_and_future_coupling.md)

<div data-mb-solution="ch29-ex01-answer" data-mb-for="ch29-ex01">

**解 29.1。** 若 $k^{*j}(t)=\alpha^j e^{-\beta t}t^{j-1}/(j-1)!$，则与 $k$ 再卷积，指数因子在积分内乘成 $e^{-\beta t}$，剩下 $\alpha^{j+1}\int_0^t s^{j-1}ds/(j-1)!=\alpha^{j+1}t^j/j!$。由初项归纳即得。$\alpha=1/2,\beta=1$ 时 $\alpha/(\beta-\alpha)=1$，故所求概率至多 $e^{-T/2}$。这个概率界来自不一致点数的期望，不需要它们独立。

</div>

<div data-mb-solution="ch29-ex02-answer" data-mb-for="ch29-ex02">

**解 29.2。** 对 $0<\kappa<\beta$，$m_w=\int_0^\infty\alpha e^{-(\beta-\kappa)u}du=\alpha/(\beta-\kappa)$。平稳历史误差为 $\bar\lambda\alpha e^{-\beta t}/\beta$，所以 $B_w=\bar\lambda\alpha/(\beta(\beta-\kappa))$。要 $m_w<1$，即 $0<\kappa<\beta-\alpha$，代式 (29.3) 就给任意这样 $\kappa$ 的指数时间表界。极限值 $\kappa=\beta-\alpha$ 时这一加权上界的分母为零，不能取端点。

</div>

<div data-mb-solution="ch29-ex03-answer" data-mb-for="ch29-ex03">

**解 29.3。** $m=c/v<1$。任取 $0<p<v-1$，$\int (1+u)^{p+1}k(u)du<\infty$；因此选择足够小的 $\varepsilon$ 后，$w=(1+\varepsilon t)^p$ 使 $m_w<1$。由式 (29.4) 换序，$B_w=\bar\lambda\int k(u)\int_0^u w(t)dt\,du$，里层积分的增长比 $w(u)$ 多一阶，至多常数乘 $(1+u)^{p+1}$。于是 $B_w$ 有限，而式 (29.3) 中 $1/w(T)=O(T^{-p})$。这里多一阶来自把整段平稳旧史的尾影响积分进来，不是核只要做 $p$ 阶加权传播就够。

</div>

<div data-mb-solution="ch29-ex04-answer" data-mb-for="ch29-ex04">

**解 29.4。** 令 $A=\mathbf1_E$（过去事件）、$B=\mathbf1_F$（未来事件），$B'$ 是同一未来规则在独立过去副本上的值。$\mathbb P(E\cap F)-\mathbb P(E)\mathbb P(F)=\mathbb E[A(B-B')]$，因指示差恒不超过一，绝对值至多两张未来时间表不同的概率，再由式 (29.3) 受 $B_w/((1-m_w)w(T))$ 控制，其中 $B_w$ 用两份历史的误差（最多为式 (29.4) 对应值的两倍）。第二份过去独立使 $B'$ 不读取 $E$ 里已有的随机信息。共享零后的候选不破坏这一点，因为这些候选本来独立于两份过去，同时使两份未来有可能对齐。

</div>

<div data-mb-solution="ch29-ex05-answer" data-mb-for="ch29-ex05">

**解 29.5。** 取 $w\equiv1$，式 (29.3) 给出 $\int_0^\infty d\le(\int b)/(1-m)<\infty$。由窄带计数，这正控制全部正时间内差异计数的期望；非负扩展整数变量若以正概率等于无穷，其期望便是无穷，故几乎必然只有有限多个点不同。另外 $\int_T^\infty d(t)dt\to0$，提供最终能对齐的概率结论，但普通可积函数的尾可以任意慢，不自动产生指数上界。为证指数衰减需要另验加权传播和历史项。

</div>


## 第三十章

[返回本章](30_poisson_event_likelihood_and_binning_information.md)

<div data-mb-solution="ch30-ex01-answer" data-mb-for="ch30-ex01">

令 $F=\int_0^T f(t)\,dt$。给全窗总数，位置密度为 $f(t)/F$，与 $\theta$ 无关，所以总数充分。它为参数 $\theta F$ 的 Poisson 变量；得分是 $n/\theta-F$，方差为 $\theta F/\theta^2=F/\theta$。用完整记录核对，$s_\theta(t)=1/\theta$ 在整个窗恒定，式（30.3）给相同结果且位置损失为零。

</div>

<div data-mb-solution="ch30-ex02-answer" data-mb-for="ch30-ex02">

设 $c=e^\alpha$。完整信息用 $s=(1,t)^{\mathsf T}$ 积分，总数信息用格内平均 $(1,1/2)^{\mathsf T}$，分别为
$$
 c\begin{pmatrix}1&1/2\\1/2&1/3\end{pmatrix},
 \qquad
 c\begin{pmatrix}1&1/2\\1/2&1/4\end{pmatrix}.
$$
截距未知时，要从斜率得分中除去对截距得分的正交投影，所得方差为 $I_{\beta\beta}-I_{\beta\alpha}^2/I_{\alpha\alpha}$。完整记录给 $c/12$，而总数给零。后者两个得分恰为比例 $1:1/2$，一次样本总数的均值方向并无另一个线性独立变化。

</div>

<div data-mb-solution="ch30-ex03-answer" data-mb-for="ch30-ex03">

两个强度全窗积分都为一，所以总数同为 $\operatorname{Pois}(1)$，相对熵为零。完整记录中 $\int(\lambda-\nu)=0$，故
$$
 D(P_\lambda\|P_\nu)
  =\tfrac12\left[(1+\delta)\log\frac{1+\delta}{1-\delta}
             +(1-\delta)\log\frac{1-\delta}{1+\delta}\right]
  =\delta\log\frac{1+\delta}{1-\delta}>0 .
$$
全窗平均数相等时，损失在本例完全来自（30.4）的格内位置分布。

</div>

<div data-mb-solution="ch30-ex04-answer" data-mb-for="ch30-ex04">

$s_\theta(t)=1+2\theta t/(1+\theta^2t)$，在 $\theta=0$ 时恒为一，故信息损失为零，完整与格计数的信息都为一。但位置密度为 $(1+\theta^2t)/(1+\theta^2/2)$，当 $\theta\ne0$ 时随时间变化，而在 $\theta=0$ 时是均匀的。给定总数为一就能看到条件位置律改变，按命题 30.1 总数不充分。这个反例并非因为零点信息本来就是零。

</div>

<div data-mb-solution="ch30-ex05-answer" data-mb-for="ch30-ex05">

写 $u=\Lambda(A)$、$v=\Lambda(B)$、$s_A=\bar s_A$、$s_B=\bar s_B$。旧格平均为 $(u s_A+v s_B)/(u+v)$，格计数信息的差即
$$
 u s_As_A^{\mathsf T}+v s_Bs_B^{\mathsf T}
 -\frac{(u s_A+v s_B)(u s_A+v s_B)^{\mathsf T}}{u+v}
 =\frac{uv}{u+v}(s_A-s_B)(s_A-s_B)^{\mathsf T}.
$$
所以秩至多一，当且仅当两新格的平均得分不同才有秩一。即使在旧格内某些时刻的得分不同，如果 A、B 的平均恰相同，这一次拆分仍不增加信息。

</div>

## 第三十一章

[返回本章](31_poisson_high_resolution_optimal_time_bins.md)

<div data-mb-solution="ch31-ex01-answer" data-mb-for="ch31-ex01">

零参数时 $\lambda=1$、$s(t)=t$。每格条件位置均匀，$s$ 方差是长度平方除以十二，所以总损失精确为 $\sum_J h_J^3/12$。两格在 $0.3$ 分开的损失是 $(0.3^3+0.7^3)/12=37/1200$，中点切割则是 $1/48$，更小。对任意 $m$，固定 $\sum h_J=1$，由三次函数严格凸性，$\sum h_J^3\ge1/m^2$，仅在等长时取等，因此均匀网格是有限 $m$ 下的精确最优。

</div>

<div data-mb-solution="ch31-ex02-answer" data-mb-for="ch31-ex02">

$g_*(t)=e^t/(e-1)$，其积分到 $t_j$ 为 $(e^{t_j}-1)/(e-1)=j/m$，即 $t_j=\log[1+(e-1)j/m]$。由（31.4），最优 $m^2$ 损失限为 $(e-1)^3/12$。均匀格取 $g=1$，限为 $\int_0^1 e^{3t}\,dt/12=(e^3-1)/36$。$e^t$ 不是常数，故 Hölder 等号条件排除均匀格达到同一系数。

</div>

<div data-mb-solution="ch31-ex03-answer" data-mb-for="ch31-ex03">

$s(t)=t^2$，故 $a(t)=4t^2$。理想密度归一后为 $(5/3)t^{2/3}$，在零点为零，不满足定理对固定设计密度的严格正下界。以 $g_\eta(t)=(4^{1/3}t^{2/3}+\eta)/\int_0^1(4^{1/3}u^{2/3}+\eta)\,du$，每个固定 $\eta>0$ 都可用（31.3），再令 $\eta\downarrow0$。下确界是 $\bigl[4^{1/3}(3/5)\bigr]^3/12=9/125$。交换次序可能引入随 $m$ 变坏的最小密度，不能只凭固定密度的高分辨率证明声称误差仍统一。

</div>

<div data-mb-solution="ch31-ex04-answer" data-mb-for="ch31-ex04">

截距得分坐标恒为一，故完整与分格的截距信息同为 $\int\lambda$；交叉信息，对完整是 $\int t\lambda(t)\,dt$，对分格是 $\sum_J\Lambda(J)\bar t_J$，两者相等。两种观察下的斜率有效信息都是斜率信息 $I_{\beta\beta}$ 减去 $I_{\beta\alpha}^2/I_{\alpha\alpha}$，这个投影扣项相同，故两者的差恰等于直接看斜率的格内协方差损失。未知截距影响可达到的绝对信息，但没有另加格内损失。

</div>

<div data-mb-solution="ch31-ex05-answer" data-mb-for="ch31-ex05">

零点 $\lambda=1$，$s(t)=(t,t^2)^{\mathsf T}$。取（31.3）的迹得权重 $\|s'(t)\|^2=1+4t^2$，故最优正密度与 $(1+4t^2)^{1/3}$ 成比例。只看第一个坐标时，权重恒为一，最优正密度是均匀的。两种权重都处处为正，Hölder 的取等密度在归一化后都是唯一的；因非恒定密度不等于均匀密度，不能用同一正连续密度同时达到两项下确界。方向选择在这里真正影响网格，而不是一种无关的描述方式。

</div>


## 第三十二章

<div data-mb-solution="ch32-ex01-answer" data-mb-for="ch32-ex01">

由位移强度公式（32.2），终点 $b$ 强度为 $2(1/2)+3(1/3)=2$，其计数服从均值二的 Poisson 分布。由（32.4），起点 $x_1$ 与终点 $b$ 的计数协方差等于配对强度 $2(1/2)=1$；因为只有从 $x_1$ 转移至 $b$ 的共同点对同时贡献两个计数。

</div>

<div data-mb-solution="ch32-ex02-answer" data-mb-for="ch32-ex02">

两窗方差分别为三、四，协方差为二，故相关系数为 $2/\sqrt{12}=1/\sqrt3$。命题 32.3 给联合空窗概率为 $\exp(-3-4+2)=e^{-5}$，大于各边缘空窗概率的乘积 $e^{-7}$。

</div>

<div data-mb-solution="ch32-ex03-answer" data-mb-for="ch32-ex03">

由（32.5），条件终点计数是独立 $\operatorname{Bin}(3,2/3)$ 与 $\operatorname{Pois}(4-2)$ 的和。条件均值为 $3(2/3)+2=4$，条件方差为 $3(2/3)(1/3)+2=8/3$。其方差小于无条件泊松方差四，因为部分共享的起点计数已固定。

</div>

<div data-mb-solution="ch32-ex04-answer" data-mb-for="ch32-ex04">

终点计数是两个独立 Bernoulli 变量之和。计数为零、一、二的概率分别是 $(3/4)(1/2)=3/8$、$(1/4)(1/2)+(3/4)(1/2)=1/2$、$(1/4)(1/2)=1/8$。均值 $3/4$，方差 $ (1/4)(3/4)+(1/2)(1/2)=7/16$。

</div>

<div data-mb-solution="ch32-ex05-answer" data-mb-for="ch32-ex05">

这里 $Pg(x)=\mu(g)/\Lambda=0$，故（32.4）给跨图协方差为零。两张整图却有同一个随机总数 $N$；若二者独立，两个总数应独立，但协方差 $\operatorname{Var}N=\Lambda>0$ 与此矛盾。特定零均值统计量无相关不意味着所依赖的完整随机对象独立。

</div>

## 第三十三章

<div data-mb-solution="ch33-ex01-answer" data-mb-for="ch33-ex01">

每个时刻的总数都是初始 $N$，故无条件协方差 $\operatorname{Cov}(N,N)=\operatorname{Var}N=\Lambda$。条件于 $N=n$，两个总数都固定为 $n$，协方差为零；这也由（33.2）中的 $n(1-1)=0$ 得到。区别来自是否把随机的全局守恒量视为已知。

</div>

<div data-mb-solution="ch33-ex02-answer" data-mb-for="ch33-ex02">

$\sin(3x)$ 的均值零、平方均值 $1/2$，对应非零波数的平方为九。由（33.4），对滞后 $u\ge0$，两时协方差为 $6(1/2)e^{-2\cdot9 u}=3e^{-18u}$。

</div>

<div data-mb-solution="ch33-ex03-answer" data-mb-for="ch33-ex03">

$f$ 的零模式能量为一，$\cos x$ 两个非零模式的总能量为 $1/2$。由（33.5），

$$
 \operatorname{Var}(Y_T)
 =4+\frac{4(T-1+e^{-T})}{T^2}.
$$

由定理 33.5，$Y_T\to N$（在 $L^2$ 中），所以随机总数方差四在极限仍在。减去 $N$ 后，平方误差的期望是非零模式的方差项，乘 $T$ 后趋于四，也可用（33.6）计算为 $2\cdot4\cdot(1/2)/1=4$。

</div>

<div data-mb-solution="ch33-ex04-answer" data-mb-for="ch33-ex04">

对任意 $u\ge0$，$P_u g=e^{-Du}\cos x$，而均匀测度下 $\int\sin x\cos x\,d\pi=0$。故（33.1）给所求协方差为零。但整张点图的总数仍完全相同、具有正方差 $\Lambda$，两张图不独立。这里零协方差来自特定空间模式的正交性。

</div>

<div data-mb-solution="ch33-ex05-answer" data-mb-for="ch33-ex05">

由于 $\pi(f)=0$，零模式不出现。对 $a>0$，由 $e^{-aT}\le1$ 得 $J_T(a)\le2/(aT)$，而非零波数满足 $D|k|^2\ge D$，因此（33.5）给

$$
 \operatorname{Var}(Y_T)\le \frac{2\Lambda}{DT}\sum_{k\ne0}|\widehat f_k|^2
 =\frac{2\Lambda}{DT}\|f\|_{L^2(\pi)}^2.
$$

对一般平方可积 $f$，先取有界的零均值截断逼近，方差界表明时间平均对 $L^2(\pi)$ 是连续映射；故可在 $L^2$ 极限下定义并保持相同界。

</div>


## 第三十四章

<div data-mb-solution="ch34-ex01-answer" data-mb-for="ch34-ex01">

二维球的体积为 $\pi r^2$，单位强度下单点归属概率由（34.1）为 $e^{-\pi r^2}$。用极坐标积分算面积期望：

$$
 \mathbb E^0V=2\pi\int_0^\infty r e^{-\pi r^2}\,dr
 =\int_0^\infty e^{-u}\,du=1.
$$

其中换元 $u=\pi r^2$。单位强度每单位面积的平均生成点数为一；上式精确核对典型生成点胞的平均面积为一。

</div>

<div data-mb-solution="ch34-ex02-answer" data-mb-for="ch34-ex02">

由（34.2）和（34.5）的二阶情形，$\operatorname{Var}^0(V)=\mathbb E^0V^2-(1/\lambda)^2\le 2/\lambda^2-1/\lambda^2=1/\lambda^2$。空间位置放大 $\lambda^{1/d}$ 后强度变为一、体积放大 $\lambda$ 倍，由命题 34.3 得 $\lambda V_\lambda$ 与单位强度典型体积同分布，故强度不再影响该尺度化变量的分布。

</div>

<div data-mb-solution="ch34-ex03-answer" data-mb-for="ch34-ex03">

第一对点的空球是 $(0,3/2)$ 和 $(-1,0)$，并集长度 $5/2$，所以两者同属零点生成胞的概率为 $e^{-2(5/2)}=e^{-5}$。第二对点位于同侧，对应区间 $(0,3/2)$ 与 $(0,1)$ 嵌套，并集长度 $3/2$，故联合概率为 $e^{-3}$。嵌套事件与分属两半轴的独立空区间事件不同。

</div>

<div data-mb-solution="ch34-ex04-answer" data-mb-for="ch34-ex04">

取 $x=4$，式（34.7）给 $P^0(\lambda V\ge4)\le4e^{-3}$，约为 $0.1991$。仅用平均体积 $\mathbb EV=1/\lambda$ 的 Markov 不等式，界为 $(1/\lambda)/(4/\lambda)=1/4$。在此阈值上，指数矩界更小。

</div>

<div data-mb-solution="ch34-ex05-answer" data-mb-for="ch34-ex05">

$V=(L+R)/2$，其中独立指数变量 $L,R$ 有 $\mathbb EL^j=j!/\lambda^j$。展开立方并按独立性取矩：

$$
 \mathbb E^0V^3=\frac{6+3\cdot2+3\cdot2+6}{8\lambda^3}
 =\frac3{\lambda^3}.
$$

通用界（34.5）取 $k=3$ 为 $6/\lambda^3$，一维真实值是其一半。

</div>

## 第三十五章

<div data-mb-solution="ch35-ex01-answer" data-mb-for="ch35-ex01">

由（35.5），典型胞 $V\sim\operatorname{Gamma}(2,4)$，零胞 $W\sim\operatorname{Gamma}(3,4)$，后一参数为速率。典型胞均值 $2/4=1/2$、方差 $2/16=1/8$；零胞均值 $3/4$、方差 $3/16$。零胞平均尺寸为典型胞的 $3/2$ 倍。

</div>

<div data-mb-solution="ch35-ex02-answer" data-mb-for="ch35-ex02">

由（35.1），$\mathbb EW=\lambda\mathbb E^0V^2$，且 $\mathbb E^0V=1/\lambda$。因此

$$
 \mathbb EW-\mathbb E^0V
 =\lambda[\mathbb E^0V^2-(\mathbb E^0V)^2]
 =\lambda\operatorname{Var}^0(V).
$$

若 $\sqrt{\operatorname{Var}^0(V)}/\mathbb E^0V=c$，则方差为 $c^2/\lambda^2$，从而 $\mathbb EW=(1+c^2)/\lambda$。

</div>

<div data-mb-solution="ch35-ex03-answer" data-mb-for="ch35-ex03">

条件在最近点位于右边的事件 $D_+<D_-$ 上，最小距离 $D=D_+$ 仍为速率 $2\lambda$ 的指数变量。设 $E=D_--D_+$，则

$$
 P(E>r|D=d,D_+<D_-)=e^{-\lambda r},\qquad r\ge0,
$$

由左侧独立指数变量在已超过 $d$ 条件下的无记忆性得到。右侧表达式不依赖 $d$，故 $E$ 与 $D$ 独立，$E$ 为速率 $\lambda$ 的指数变量。左侧最近点距离本身为 $D+E$，与最近距离 $D$ 并不独立。

</div>

<div data-mb-solution="ch35-ex04-answer" data-mb-for="ch35-ex04">

速率二的形状三 Gamma 尾在 $x=1$ 时为 $e^{-2}(1+2+2^2/2)=5e^{-2}$；形状二 Gamma 尾为 $e^{-2}(1+2)=3e^{-2}$。两式可分别通过积分密度 $(2^3/2)x^2e^{-2x}$ 和 $4xe^{-2x}$，逐次分部积分得到。于是零胞的长度超过一的概率严格更高。

</div>

<div data-mb-solution="ch35-ex05-answer" data-mb-for="ch35-ex05">

相对位置 $U$ 在 $[0,1]$ 均匀且独立于 $W$，故 $D_L=UW,D_R=(1-U)W$。由（35.5），$\mathbb EW=3/(2\lambda)$、$\mathbb EW^2=3/\lambda^2$。又 $\mathbb EU=1/2$、$\mathbb E[U(1-U)]=\int_0^1u(1-u)\,du=1/6$，所以

$$
 \mathbb ED_L=\frac3{4\lambda},\qquad
 \mathbb E(D_LD_R)=\frac1{2\lambda^2}.
$$

</div>

<div data-mb-solution="ch36-ex01-answer" data-mb-for="ch36-ex01">

$\alpha=2/4=1/2$，$v_2=\pi$，而 $\mathbb E\sqrt M=(0+2)/2=1$，故 $c=\pi$。尾强度为 $\pi y^{-1/2}$，最大贡献分布为 $\mathbb P(J\le y)=\exp(-\pi y^{-1/2})$。由 $\Gamma(1/2)=\sqrt\pi$，变换为 $\exp(-\pi^{3/2}\sqrt t)$。

</div>

<div data-mb-solution="ch36-ex02-answer" data-mb-for="ch36-ex02">

记 $C=c\Gamma(1-\alpha)$。独立和的变换是 $\exp(-C(a^\alpha+b^\alpha)t^\alpha)$，要与 $\exp(-Cq^\alpha t^\alpha)$ 相同，须 $q=(a^\alpha+b^\alpha)^{1/\alpha}$；由变换唯一性这也充分。指定值为 $(\sqrt2+\sqrt8)^2=18$。

</div>

<div data-mb-solution="ch36-ex03-answer" data-mb-for="ch36-ex03">

超过 $u$ 的个数是均值 $m=cu^{-\alpha}$ 的泊松变量，故恰有两份的概率为 $e^{-m}m^2/2$。两侧区间的泊松限制相互独立；这也可先对 $[\varepsilon,u]$ 的有限贡献和使用独立性，再令 $\varepsilon\downarrow0$。因此没有大贡献并不改变小贡献和的期望，仍为 $\int_0^u c\alpha y^{-\alpha}dy=c\alpha u^{1-\alpha}/(1-\alpha)$。

</div>

<div data-mb-solution="ch36-ex04-answer" data-mb-for="ch36-ex04">

令 $e^{-c y^{-\alpha}}=1/2$，中位数为 $(\lambda v_d/\log 2)^{1/\alpha}$。若最近距离为 $R$，则 $J=R^{-\beta}$，且 $\{J\le y\}$ 等同于半径 $y^{-1/\beta}$ 的开球无点，所以概率为 $e^{-\lambda v_d y^{-d/\beta}}$；这给出同一个中位数。

</div>

<div data-mb-solution="ch36-ex05-answer" data-mb-for="ch36-ex05">

标记密度为 $q u^{-q-1}$（$u>1$），所以 $\mathbb EM^\alpha=q\int_1^\infty u^{\alpha-q-1}du$，仅在 $q>\alpha$ 时有限，此时等于 $q/(q-\alpha)$。定理 36.2 和 36.3 节的发散判别给充要条件 $q>\alpha$。因为 $\alpha<1$，可取 $\alpha<q\le1$，这时一阶矩仍发散但总和几乎必然有限。

</div>

<div data-mb-solution="ch37-ex01-answer" data-mb-for="ch37-ex01">

式（37.1）给 $\mathbb P(I>u)\sim2u^{-1/2}$。由于 $J>u$ 蕴含 $I>u$，所以 $\mathbb P(J\le u\mid I>u)=1-\mathbb P(J>u)/\mathbb P(I>u)$，由同一等价式趋零。

</div>

<div data-mb-solution="ch37-ex02-answer" data-mb-for="ch37-ex02">

$1$ 维单位球长度为 $2$，因此 $A_1=2(1+1/(2-1))=4$、$A_2=2(1+1/(4-1))=8/3$。则均值 $4\lambda/a$、方差 $8\lambda/(3a^3)$。若 $\lambda a\to\infty$，$\{I_{\lambda,a}-4\lambda/a\}/\sqrt{8\lambda/(3a^3)}$ 依分布趋标准正态。

</div>

<div data-mb-solution="ch37-ex03-answer" data-mb-for="ch37-ex03">

用（37.4）约掉相同的长度幂，标准差除以均值为 $\sqrt{A_2}/(A_1\sqrt{\lambda a^d})=\sqrt{A_2}/(A_1\sqrt h)$，所以随 $h\downarrow0$ 发散。分布收敛本身不推出一阶或二阶矩收敛；此处稳定极限本就无有限均值，故没有矛盾。

</div>

<div data-mb-solution="ch37-ex04-answer" data-mb-for="ch37-ex04">

$h=n^{2-2\kappa}$。若 $\kappa<1$，它趋无穷，$A_1=2\pi,A_2=4\pi/3$，故从原读数中减去 $2\pi n^{2+2\kappa}$ 并除以 $\sqrt{4\pi/3}\,n^{1+3\kappa}$，得到标准正态极限。若 $\kappa=1$，$h=1$，读数除以 $n^4$ 后与 $I_{1,1}$ 同律（不是只在极限近似）。若 $\kappa>1$，$h\to0$，同样除以 $n^4$ 后趋未截平的单位强度和，其 Laplace 变换为 $\exp(-\pi^{3/2}\sqrt t)$。

</div>

<div data-mb-solution="ch37-ex05-answer" data-mb-for="ch37-ex05">

由于 $x\ge1$，$J>xu$ 自动保证 $I>u$，条件概率恰为 $(1-e^{-c(xu)^{-\alpha}})/\mathbb P(I>u)$。分子比 $c u^{-\alpha}$ 多一个因子 $x^{-\alpha}$，分母由（37.1）与 $c u^{-\alpha}$ 等价，所以极限是 $x^{-\alpha}$。不须使用（37.2）。

</div>


## 第三十八章

<div data-mb-solution="ch38-ex01-answer" data-mb-for="ch38-ex01">

当差为 2，几何级数公式的大小平方分子为 $\sin^2(\pi r\cdot2/N)=\sin^2\pi=0$，协方差为零。差为 1 时，分子为 1，分母为 $64\sin^2(\pi/8)$；留点协方差是 $-1/(64\sin^2(\pi/8))=-(2+\sqrt2)/32$。核是所选频率向量的内积，对某些距离各相位正好抵消；固定总数并不会让不同距离的协方差都相同。

</div>

<div data-mb-solution="ch38-ex02-answer" data-mb-for="ch38-ex02">

令 $p=r/N$。计数是两个指示之和，方差为 $2p(1-p)+2(-|K(0,1)|^2)$。跨边界公式中，对每个窗内点的总核平方和为 $p$，扣除本点平方 $p^2$ 和另一个窗内点的模平方 $|K(0,1)|^2$。两点相加，再次得到 $2p(1-p)-2|K(0,1)|^2$。

</div>

<div data-mb-solution="ch38-ex03-answer" data-mb-for="ch38-ex03">

逐个代入 $\min(3,d,12-d)$，依次为 $1,2,3,3,3,1$。原窗口为 $\{0,1,2\}$，向前走 1 步或向后走 1 步，移动后各剩两个公共位置；向后走 1 步在模 12 的圆周上就是走 11 步。每个方向各有一个起点越出窗口。

</div>

<div data-mb-solution="ch38-ex04-answer" data-mb-for="ch38-ex04">

秩一时恰选一个点，而唯一的频率列在每处绝对值均为 $1/\sqrt N$，故该点在圆周上均匀。$M_B\sim\mathrm{Bernoulli}(\ell/N)$，方差为 $(\ell/N)(1-\ell/N)$，始终有界。对 $N\to\infty$，频率比例 $r/N=1/N$ 趋零，不满足命题用来统一控制余弦和的下界假设。

</div>

<div data-mb-solution="ch38-ex05-answer" data-mb-for="ch38-ex05">

写 $a_d=A_d-A_{d-1}$、$A_0=0$ 后移项，得 $\sum_{d=1}^\ell a_d/d=A_\ell/\ell+\sum_{d=1}^{\ell-1}A_d(1/d-1/(d+1))$。最后一和每个权重都非负，连同首项的权重相加为 $1/\ell+1-1/\ell=1$，故绝对值不超过 $M$。

</div>

## 第三十九章

<div data-mb-solution="ch39-ex01-answer" data-mb-for="ch39-ex01">

两个对角元为 $1/2$，非对角元相差一个复共轭，所以特征值为 $1/2\pm|K(0,1)|$。空窗概率是两个方向都不出现，等于 $(1/2-|K(0,1)|)(1/2+|K(0,1)|)$；两点都出现也给同一个乘积。由练习 38.1，二者均为 $1/4-(2+\sqrt2)/32=(6-\sqrt2)/32$。

</div>

<div data-mb-solution="ch39-ex02-answer" data-mb-for="ch39-ex02">

取全窗口时谱有 $r$ 个 1 与 $N-r$ 个 0，生成函数为 $z^r$，所以总点数恒为 $r$。但单点留点概率为 $r/N\in(0,1)$；总数固定只要求多个指示一起守恒，不要求每一个恒定。

</div>

<div data-mb-solution="ch39-ex03-answer" data-mb-for="ch39-ex03">

记 $I_x$ 为留点指示。单点概率为 $p=r/N$；两个指定点共同留下的概率为 $r(r-1)/(N(N-1))$，因此协方差为 $-p(1-p)/(N-1)$。长度 $\ell$ 的计数方差等于 $\ell p(1-p)-\ell(\ell-1)p(1-p)/(N-1)=\ell p(1-p)(N-\ell)/(N-1)$。

</div>

<div data-mb-solution="ch39-ex04-answer" data-mb-for="ch39-ex04">

$\ell\le N/4$ 对充分大的 $N$ 成立，频率比例也保持在固定的内区间。$\log\ell=(1/3)\log N+o(1)$，故方差为 $(3\pi^2)^{-1}\log N+O(1)$，可用的渐近标准差为 $\sqrt{\log N}/(\pi\sqrt 3)$。计数减去其精确均值 $(r/N)\ell$ 再除这个标准差，仍弱收敛到标准正态。

</div>

<div data-mb-solution="ch39-ex05-answer" data-mb-for="ch39-ex05">

两个方差各为 $\pi^{-2}\log\ell+O_\eta(1)$，协方差为 $-(2\pi^2)^{-1}\log\ell+O_\eta(1)$。差值方差是两者方差相加再减两倍协方差，故首项为 $(3/\pi^2)\log\ell$。把它们错误地当成独立时只剩 $(2/\pi^2)\log\ell$，于是低估差值波动；对和的误差方向则相反。

</div>


## 第四十章　按质量抽走一个伽马原子，剩下的会怎样

<div data-mb-solution="ch40-ex01-answer" data-mb-for="ch40-ex01">

$M(A),M(A^c)$ 独立，分别为形状 $1,3$、率一的伽马变量。因此 $G(A)=M(A)/(M(A)+M(A^c))\sim\operatorname{Beta}(1,3)$，并独立于 $T=M(A)+M(A^c)$。二阶矩是 $(1\cdot2)/(4\cdot5)=1/10$。

</div>

<div data-mb-solution="ch40-ex02-answer" data-mb-for="ch40-ex02">

由 $W=1-V_1$ 的密度 $\theta w^{\theta-1}$ 可知，$-\log W$ 服从率 $\theta$ 的指数律。$-\log R_m$ 是 $m$ 个此类独立变量的和，服从形状 $m$、率 $\theta$ 的伽马律。又 $\mathbb E R_m=(\theta/(\theta+1))^m$，马尔可夫不等式给出 $\Pr(R_m>\varepsilon)\le \varepsilon^{-1}(\theta/(\theta+1))^m$。

</div>

<div data-mb-solution="ch40-ex03-answer" data-mb-for="ch40-ex03">

记公分母 $D=(\theta+1)(\theta+2)$。三个同点为 $2/D$；任何指定的两标签成对、余一标签单独的分割概率为 $\theta/D$，共有三种，故恰两块为 $3\theta/D$；全为单标签块为 $\theta^2/D$。三者之和为 $(\theta^2+3\theta+2)/D=1$。

</div>

<div data-mb-solution="ch40-ex04-answer" data-mb-for="ch40-ex04">

第一笔必新增一个点，第 $j+1$ 笔在已有 $j$ 个标签时新增的概率恒为 $\theta/(\theta+j)$。所以 $\mathbb E K_n=1+\sum_{j=1}^{n-1}\theta/(\theta+j)$。与调和级数比较，差项绝对可和，得 $\theta\log n+O(1)$。$\theta=2,n=3$ 时是 $1+2/3+1/2=13/6$。

</div>

<div data-mb-solution="ch40-ex05-answer" data-mb-for="ch40-ex05">

把每个点大小乘 $\beta$，写 $z=\beta x$，则 $x^{-1}dx=z^{-1}dz$、$e^{-\beta x}=e^{-z}$。因此缩放后的图就是本章率一模型。每个质量比例及按比例选择的删除规则在共同比例缩放下不变；未缩放的总量为率一总量除以 $\beta$，即形状 $\theta$、率 $\beta$ 的伽马律。

</div>

## 第四十一章　稳定原子依次被抽走，为什么每次删除都改变参数

<div data-mb-solution="ch41-ex01-answer" data-mb-for="ch41-ex01">

由伽马函数递推，
$$
\frac{c_\alpha m_{\vartheta+\alpha}}{m_\vartheta}
=\frac{\alpha(1+\vartheta/\alpha)\Gamma(1+\vartheta)}
 {\Gamma(1-\alpha)\Gamma(1+\vartheta+\alpha)}
=\frac{\Gamma(1+\vartheta)}
 {\Gamma(1-\alpha)\Gamma(\vartheta+\alpha)}.
$$
这恰是两个形状参数为 $1-\alpha$ 与 $\vartheta+\alpha$ 的 beta 密度常数，包含 $\vartheta=0$。

</div>

<div data-mb-solution="ch41-ex02-answer" data-mb-for="ch41-ex02">

分割式给出一个三标签块的概率 $(1/2)(3/2)/(1\cdot2)=3/8$，指定的二加一分割概率 $(1/2)(1/2)/2=1/8$，共有三种，故恰两块为 $3/8$；全分开的概率为 $(1/2)\cdot1/2=1/4$。预测规则亦给全同概率 $(1/2)(3/4)=3/8$，全分开概率 $(1/2)(1/2)=1/4$，剩下 $3/8$。

</div>

<div data-mb-solution="ch41-ex03-answer" data-mb-for="ch41-ex03">

$\vartheta=0$ 时，给定 $n$ 个标签的分割，新增概率为 $\alpha K_n/n$。令 $u_n=\mathbb EK_n$，则 $u_1=1$、$u_{n+1}=(1+\alpha/n)u_n$。因此
$$
u_n=\prod_{j=1}^{n-1}(1+\alpha/j)
=\frac{\Gamma(n+\alpha)}{\Gamma(1+\alpha)\Gamma(n)}.
$$
用 Stirling 公式得到 $u_n/n^\alpha\to1/\Gamma(1+\alpha)$。

</div>

<div data-mb-solution="ch41-ex04-answer" data-mb-for="ch41-ex04">

把基本强度 $\nu_\alpha$ 下的每个原子乘 $b^{1/\alpha}$，换元后的大小强度为 $b\nu_\alpha$。因此归一比例逐图不变，总量被乘同一个常数。倾斜的分子 $T^{-\vartheta}$ 与归一常数同时被乘 $b^{-\vartheta/\alpha}$，故重加权后的归一比例律也不变。

</div>

<div data-mb-solution="ch41-ex05-answer" data-mb-for="ch41-ex05">

稳定模型的两抽重合率为 $1-\alpha$，伽马模型为 $1/(1+\theta)$，故选 $\theta=\alpha/(1-\alpha)$。三抽都相同的概率，稳定模型为 $(1-\alpha)(2-\alpha)/2$，伽马模型为 $2/[(\theta+1)(\theta+2)]=2(1-\alpha)^2/(2-\alpha)$。相减得 $\alpha^2(1-\alpha)/[2(2-\alpha)]>0$；校准一个二阶事件并不保证更高阶事件也匹配。

</div>

## 第四十二章

<div data-mb-solution="ch42-ex01-answer" data-mb-for="ch42-ex01">

**解 42.1。** 一维体积为长度 $V$，取 $2,6$，故 $m=4$、$\mathbb E V^2=20$。大球体积的无条件标记平均为 $\mathbb E[V\mathbf1\{R>2\}]=3$，所以 $p_\ell=1-e^{-3/2}$。大小两部分的二阶矩分别是 $18$ 与 $2$，代入第 42.3 节的上界为 $9+p_\ell^2$。

</div>

<div data-mb-solution="ch42-ex02-answer" data-mb-for="ch42-ex02">

**解 42.2。** 已被小球覆盖又被大球覆盖的地方，若直接记为 $I_\ell$，会多计一。用独立性，$\mathbb E[D(0)D(h)]=\mathbb E[U_s(0)U_s(h)]\mathbb E[I_\ell(0)I_\ell(h)]$。后一个因子为 $C_\ell(h)+p_\ell^2$，再扣掉 $(\mathbb E U_s)^2 p_\ell^2$，剩下 $\mathbb E[U_s(0)U_s(h)]C_\ell(h)+p_\ell^2 \operatorname{Cov}(U_s(0),U_s(h))$。最后的协方差等于 $C_s(h)$，说明即使大粒子本身远距离不共享，也要留意小球遮去大球新增覆盖的情况。

</div>

<div data-mb-solution="ch42-ex03-answer" data-mb-for="ch42-ex03">

**解 42.3。** 忽略固定归一常数，$\mathbb E V$ 的和式为 $\sum_{k\ge0}v_d\,2^{dk}2^{-3dk/2}$，是收敛几何级数。二阶体积矩的和为 $\sum_{k\ge0}v_d^2\,2^{2dk}2^{-3dk/2}$，各项反而增长，故发散。由第 42.2 节，覆盖比例仍均方趋于 $p$，而 $L^{d/2}(\widehat p_L-p)$ 的方差趋于无穷：一致性与常规方差尺度是两个问题。

</div>

<div data-mb-solution="ch42-ex04-answer" data-mb-for="ch42-ex04">

**解 42.4。** 对任意固定 $S>0$，只取积分中 $\|h\|\le S$ 的部分。在 $L\ge 2S$ 时，所有坐标因子均至少为 $1/2$，故 $L^d\operatorname{Var}(\widehat p_L)\ge 2^{-d}\int_{\|h\|\le S}C(h)\,dh$。令固定的 $S$ 增大，右端可任意大，所以归一化方差发散。这只给二阶矩的一条信息；稀有的大误差可让二阶矩失去一致可积性，不能只据此判定其他尺度上的弱极限。

</div>

<div data-mb-solution="ch42-ex05-answer" data-mb-for="ch42-ex05">

**解 42.5。** 设 $v_2=\mathbb E V^2$、$t_2=\mathbb E[V^2\mathbf1\{R>r_0\}]$。由 Cauchy–Schwarz，$(\mathbb E[V\mathbf1\{R>r_0\}])^2\le \Pr(R>r_0)t_2\le t_2$，故 $p_\ell^2\le\lambda^2 t_2$。于是中心化余项均方在平方根体积尺度上不超过 $\lambda t_2+\lambda^3v_2t_2$，对窗口大小一致趋零。

</div>

## 第四十三章

<div data-mb-solution="ch43-ex01-answer" data-mb-for="ch43-ex01">

**解 43.1。** 平均长度 $m=2\alpha/(\alpha-1)=6$，故单点覆盖率为 $1-e^{-6\lambda}$。远距重叠常数为 $2^\alpha/(\alpha-1)=2^{5/2}$，协方差主项为 $k|h|^{-1/2}$，其中 $k=\lambda e^{-12\lambda}2^{5/2}$。单位区间的双重积分系数为 $2/[(1-1/2)(2-1/2)]=8/3$，所以 $\operatorname{Var}(\widehat p_L)\sim (8/3)kL^{-1/2}$。

</div>

<div data-mb-solution="ch43-ex02-answer" data-mb-for="ch43-ex02">

**解 43.2。** $m=4$，$c_{2,1}=4$，故远距系数 $k=4\lambda e^{-8\lambda}$。因 $s_0=2$，窗口方差主项是 $8\lambda e^{-8\lambda} L^{-1}\log L$。独立的单位长度估算只产生 $L^{-1}$；它漏掉了相隔不同数量级的区域仍可能由同一个长粒子覆盖而产生的对数累积。

</div>

<div data-mb-solution="ch43-ex03-answer" data-mb-for="ch43-ex03">

**解 43.3。** $d=2,\alpha=3$ 时 $\beta=1<d$，方差是 $L^{-1}$ 的量级。$\alpha=4$ 到达 $\alpha=2d$，量级为 $L^{-2}\log L$。$\alpha=5$ 时二阶体积矩有限，方差为 $L^{-2}$ 的量级；只有这一种能直接使用定理 42.2，在 $L$ 倍覆盖比例的中心化误差下取得高斯极限。

</div>

<div data-mb-solution="ch43-ex04-answer" data-mb-for="ch43-ex04">

**解 43.4。** 两者平均体积都为六，故单点覆盖率都是 $1-e^{-6\lambda}$。固定半径时相距超过六的两点覆盖独立，长期协方差可积，窗口方差随 $L^{-1}$ 下降。Pareto 模型则由练习 43.1 给 $L^{-1/2}$ 的下降速度，明显较慢。单点覆盖率只看平均体积与强度的乘积，不能区分两种模型。

</div>

<div data-mb-solution="ch43-ex05-answer" data-mb-for="ch43-ex05">

**解 43.5。** 体积的平均乘上 $a^d$，强度除以 $a^d$，所以 $\lambda m$ 不变。缩放交集给 $q_{\mathrm{new}}(h)=a^d q(h/a)$，因此 $\lambda_{\mathrm{new}}q_{\mathrm{new}}(h)=\lambda q(h/a)$。把两式代回协方差公式，得到 $C_{\mathrm{new}}(h)=C(h/a)$。原先的幂律 $k\|h\|^{-\beta}$ 于是变为 $a^\beta k\|h\|^{-\beta}$，即远距离系数乘上 $a^\beta$。

</div>
