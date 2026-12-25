# 第一百二十七章　避开指定素数的剩余类：Selberg 筛的平方权究竟怎样选

给定一个整数区间，要求区间中的整数避开若干小素数的指定剩余类。精确容斥原则上能完成计数，却会产生对所有素数组合的求和；素数多时，其中的累计误差可能比所求主项还大。Selberg 上界筛用一个必然非负的平方权替代容斥，再把对权的选择转化成一个可以精确求解的有限二次型极小化问题。

## 127.1 有限剩余类筛的问题

设 $\mathcal P$ 为有限素数集合。对每个 $p\in\mathcal P$，指定一组应当排除的模 $p$ 余数 $\Omega_p$，基数 $\rho(p)$ 满足 $1\le\rho(p)<p$。若某个素数的全部余数都被排除，则筛后集合为空；若没有余数被排除，则不必把该素数纳入 $\mathcal P$。写 $P=\prod_{p\in\mathcal P}p$，对任意 $d\mid P$ 定义指示
$$
 I_d(n)=\prod_{p\mid d}\mathbf 1_{n\bmod p\in\Omega_p},\qquad I_1(n)=1.
$$
所以 $I_d(n)$ 表示对 $d$ 的每个素因子，$n$ 都落入应排除余数（不是避开这些余数）。按中国剩余定理，此指示在模 $d$ 上恰有 $\rho(d)=\prod_{p\mid d}\rho(p)$ 个取一的类，空乘积 $\rho(1)=1$。记 $g(d)=\rho(d)/d$。

对给定整数集合 $\mathcal A=\{n\in\mathbb Z:L<n\le L+X\}$（$L\in\mathbb R,X\ge0$），逐余数按取整数个数计数，得到
$$
 |\mathcal A_d|:=\sum_{n\in\mathcal A}I_d(n)
 =Xg(d)+r_d,\qquad |r_d|\le\rho(d).
 \tag{127.1}
$$
每个模 $d$ 剩余类的整数个数与 $X/d$ 的差为两个取整误差之差，模长至多一；对 $\rho(d)$ 个不交的类求和即得式子。因为 $P$ 无平方因子，这里只讨论无平方因子的 $d$。

真正想数的是 $S(\mathcal A,\mathcal P)$，即 $n\in\mathcal A$ 对所有 $p\in\mathcal P$ 均满足 $I_p(n)=0$ 的数目。精确容斥是
$$
 S(\mathcal A,\mathcal P)=\sum_{d\mid P}\mu(d)|\mathcal A_d|
 =X\prod_{p\in\mathcal P}(1-g(p))+\sum_{d\mid P}\mu(d)r_d.
$$
第一等式来自将每个整数的避开指示 $\prod_p(1-I_p(n))$ 展开。最后误差的朴素绝对界为 $\prod_p(1+\rho(p))$，其规模说明让素数集合不断扩大时不能靠逐项误差界直接使用完整容斥。

## 127.2 用平方权构造非负的上界

取实数 $D\ge1$，令 $\mathcal D=\{d\mid P:d\le D\}$，这是个关于整除下闭的有限集合（若 $d$ 在其中，其因子亦在其中）。选任意实权 $\lambda_d$（$d\in\mathcal D$），约定 $\lambda_1=1$。若 $n$ 通过所有筛选，则 $I_d(n)=0$ 对任何 $d>1$ 成立，因此
$$
 \mathbf 1_{n\text{ 通过筛选}}
   \le\left(\sum_{d\in\mathcal D}\lambda_d I_d(n)\right)^2.
$$
通过时平方值恰一；未通过时左边零而平方非负。再注意 $I_d(n)I_e(n)=I_{[d,e]}(n)$，其中 $[d,e]$ 是最小公倍数，于是
$$
 S(\mathcal A,\mathcal P)\le X Q(\lambda)
        +\sum_{d,e\in\mathcal D}|\lambda_d\lambda_e|\rho([d,e]),\qquad
 Q(\lambda)=\sum_{d,e\in\mathcal D}\lambda_d\lambda_e g([d,e]).
 \tag{127.2}
$$
这是由展开平方、使用 (127.1) 以及给余项取绝对值得到的。剩余问题是：能否精确选权使 $Q$ 最小，同时保证余项可控？

## 127.3 把二次型对角化，再精确求出极小值

对 $r\mid P$，记
$$
 h(r)=\prod_{p\mid r}\frac{1-g(p)}{g(p)},\qquad h(1)=1.
$$
因每个 $0<g(p)<1$，$h(r)>0$。在无平方因子整数的范围内有
$$
 \frac1{g(k)}=\sum_{r\mid k}h(r),\qquad
 g([d,e])=\frac{g(d)g(e)}{g(\gcd(d,e))}.
$$
第一式由对素因子展开 $\prod_{p\mid k}(1+h(p))=\prod_{p\mid k}1/g(p)$ 得出，第二式由逐素因子比较得出。令
$$
 y_r=\sum_{\substack{d\in\mathcal D\\r\mid d}}\lambda_d g(d),\qquad(r\in\mathcal D).
$$
代入 $Q$ 后，交换有限求和得
$$
 Q(\lambda)=\sum_{r\in\mathcal D} h(r)y_r^2 .
 \tag{127.3}
$$
这里出现的因子 $r\mid\gcd(d,e)$ 都在 $\mathcal D$ 中。由第六章所学的 Möbius 反演在整除关系的上端求和形式，
$$
 \lambda_dg(d)=\sum_{\substack{r\in\mathcal D\\d\mid r}}\mu(r/d)y_r .
 \tag{127.4}
$$
具体验证是代入 $y_r$ 后，一个 $\lambda_e g(e)$ 的系数为 $\sum_{d\mid r\mid e}\mu(r/d)$；若 $e=d$ 则为一，否则为零，且因整除下闭，全部中间因子都在集合内。于是约束 $\lambda_1=1$ 恰为 $\sum_{r\in\mathcal D}\mu(r)y_r=1$。

**定理 127.1（Selberg 筛的极小二次型）。** 定义
$$
 G=\sum_{r\in\mathcal D}\frac{\mu(r)^2}{h(r)}.
$$
在实数权 $\lambda$ 满足 $\lambda_1=1$ 的范围内，$Q$ 的最小值恰为 $1/G$，并由唯一权组
$$
 y_r=\frac{\mu(r)}{G h(r)},\qquad
 \lambda_dg(d)=\frac{\mu(d)}{G}
      \sum_{\substack{r\in\mathcal D\\d\mid r}}\frac1{h(r)}
 \tag{127.5}
$$
取得。此外对该权组有界
$$
 |\lambda_d|\le\frac1{g(d)h(d)}
              =\prod_{p\mid d}\frac1{1-g(p)}.
 \tag{127.6}
$$

**证明。** 由约束及 Cauchy–Schwarz，
$$
 1=\left(\sum_r\frac{\mu(r)}{\sqrt{h(r)}}\sqrt{h(r)}y_r\right)^2
 \le G\sum_r h(r)y_r^2=GQ.
$$
由于 $G\ge1$，取 (127.5) 的首式满足约束且达到等号。等号时两向量必须成比例，而约束唯一确定比例为 $1/G$；(127.4) 唯一还原权组。又 $r\mid P$ 无平方因子、$d\mid r$，所以 $\mu(r/d)\mu(r)=\mu(d)$，由 (127.4) 得第二式。若写 $r=dk$，则 $(d,k)=1$、$k\in\mathcal D$、$h(r)=h(d)h(k)$；因此 (127.5) 中的和至多 $G/h(d)$（因 $\mathcal D$ 中全为无平方因子，$\mu(k)^2=1$），除以 $Gg(d)$ 即得 (127.6)。证毕。

综上，(127.2) 给出一个有限、明确的上界，其主项为 $X/G$。下一章将用数论估计控制 $G$ 与误差。这个方法从始至终只使用非负平方权放大筛集合，所以即使主项非常准确，也不能单靠这些不等式推出有正的下界。

## 习题

<div data-mb-exercise="ch127-ex01">

取 $\mathcal P=\{2,3\}$、$\Omega_p=\{0\}$，计算模六下通过筛选的余数及完整容斥的主项比例。再在 $\mathcal A=\{1,\ldots,25\}$ 上直接核对容斥的精确值。

</div>

<div data-mb-exercise="ch127-ex02">

沿用前题但取 $D=3$，求 $h(2),h(3),G$ 和最优权 $\lambda_2,\lambda_3$。直接将权代入二次型 $Q$ 核对极小值确为 $1/G$。

</div>

<div data-mb-exercise="ch127-ex03">

设 $D\ge P$ 使得 $\mathcal D$ 包含 $P$ 的所有因子。证明此时 $1/G=\prod_{p\in\mathcal P}(1-g(p))$，且最优权恰为 $\lambda_d=\mu(d)$。说明在这个情形平方权对每个整数实际上等于其通过筛选的指示。

</div>

<div data-mb-exercise="ch127-ex04">

对任意 $\mathcal P,D$，证明 $g([d,e])$ 组成的对称矩阵（$d,e\in\mathcal D$）为正定矩阵，而不只是半正定。使用 (127.3) 与反演的唯一性。

</div>

<div data-mb-exercise="ch127-ex05">

取两组筛参数 $1\le D_1\le D_2$，而 $\mathcal P$ 不变。证明 $G(D_1)\le G(D_2)$，因此极小主项 $X/G$ 不增；并解释为什么不能由此断言 (127.2) 给出的整个上界必不增。

</div>
