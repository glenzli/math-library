# 第十五章　悬挂、稳定化与谱

球面 $S^n$ 的约化悬挂为 $S^{n+1}$，相应悬挂同态在一定次数范围内为同构。谱以结构映射组织各层空间，定义对悬挂稳定的同伦群，并允许负整数次数。本章说明 Freudenthal 稳定范围、序列预谱及稳定余纤维的基本性质，并利用长正合列计算 Moore 谱的若干同伦群。

## 15.1 从悬挂到稳定范围

对带基点空间 $X,Y$，将 $X\times\{y_0\}\cup\{x_0\}\times Y$ 在 $X\times Y$ 中压成一点，所得带基点商记为 $X\wedge Y$，称为**楔积**（smash product，区别于楔和）。约化悬挂为 $\Sigma X=S^1\wedge X$。取 $S^1=I/\partial I$，该构造就是把 $I\times X$ 的两个端面与基点柱识别为同一基点。当 $n\ge1$ 时，以立方体的边界商表示球面可得 $S^1\wedge S^n\cong S^{n+1}$，因为两个边界商的复合恰将 $I^{n+1}$ 的整个边界压成一点。对 $n=0$，取有一个基点的两点空间 $S^0$；商的定义直接给出 $S^1\wedge S^0\cong S^1$。

在这些表示中，先取立方体的边界商再乘任意空间可以继续按商拓扑计算。当 $d\ge1$ 时，记这个边界商为 $q:I^d\to S^d$。它是闭映射，且纤维紧。若 $(z,x)$ 不在闭集 $C\subseteq I^d\times X$ 在 $q\times1$ 下的像内，紧致纤维 $q^{-1}(z)$ 可用有限多个开矩形的第一分量覆盖，使相应开矩形均与 $C$ 不交，且第二分量均包含 $x$。将这些第一分量的并记为 $U$，第二分量的交记为 $V$，则 $U\times V$ 避开 $C$。$S^d\setminus q(I^d\setminus U)$ 是 $z$ 的开邻域，其原像包含于 $U$，故与 $V$ 的积同所述像不交。因此 $q\times1$ 是闭满射，特别是商映射。

由区间表示与引理 14.1，保基点映射 $\Sigma X\to Y$ 等价于 $X\to\Omega Y$ 的保基点映射。将前者与商映射复合为定义在 $I\times X$ 上的映射，在区间的两端及基点柱都取 $Y$ 的基点，对应于一族连续依赖于参数且基于该点的环路，并把 $x_0$ 送到常值环路。逆向构造由求值映射经悬挂的商拓扑诱导。两种操作互逆，并与前后复合相容。

带基点映射 $S^k\to X$ 的悬挂给出 $S^{k+1}\to\Sigma X$。保基点同伦诱导悬挂后映射的保基点同伦。对 $k\ge1$，沿立方体坐标的拼接与悬挂相容，故悬挂诱导群同态；$k=0$ 时首项按带基点集合解释。因而得到稳定化序列

$$
\pi_k(X)\longrightarrow\pi_{k+1}(\Sigma X)
\longrightarrow\pi_{k+2}(\Sigma^2 X)\longrightarrow\cdots.
$$

**外部输入定理 15.1（Freudenthal 的稳定范围）**　设带基点的 CW 复形 $X$ 为 $(r-1)$ 连通，$r\ge1$，即道路连通且 $\pi_i(X)=0$ 当 $1\le i<r$。悬挂同态在 $k<2r-1$ 时是同构，在 $k=2r-1$ 时是满射。对带基点的 CW 复形，可用约化悬挂。这里仅调用稳定范围；证明由同伦切除推得。 [Hatcher, *Algebraic Topology*, Corollary 4.24](https://pi.math.cornell.edu/~hatcher/AT/ATch4.pdf#page=24)

例如对维数为 $\ell\ge1$ 的球面 $S^\ell$，由胞腔逼近可取 $r=\ell$。固定整数 $k$，在 $k+\ell\ge2$ 的余终指标范围内，序列 $\pi_{k+\ell}(S^\ell)$ 的悬挂同态在 $\ell>k+1$ 时均在同构范围。对 $k<0$，这些群在 $\ell$ 充分大时因 $k+\ell<\ell$ 而为零。对 $k=0$，当 $\ell\ge2$ 时，第十一章给出 $\pi_\ell(S^\ell)\cong\mathbb Z$，由恒等映射生成；悬挂把恒等送到恒等。因此零次稳定同伦群为 $\mathbb Z$。

## 15.2 预谱与稳定同伦群

一个**序列预谱** $E$ 包含带基点空间 $E_j$（$j\ge0$）和带基点结构映射 $\Sigma E_j\to E_{j+1}$。结构映射将悬挂后的同伦类映至下一层。对整数 $k$，定义

$$
\pi_k^{\mathrm{st}}E=\varinjlim_j\pi_{k+j}(E_j),
$$

其中取满足 $k+j\ge2$ 的指标计算余极限，连接同态是悬挂后复合结构映射。该指标子集在原指标集中余终，所以提高起始层不会改变群。预谱映射是与结构映射交换的一族带基点映射，诱导各次稳定同伦群上的同态；在各次稳定同伦群上诱导同构的映射称为**稳定弱等价**。

由悬挂与带基点环路空间的伴随，结构映射可写成 $E_j\to\Omega E_{j+1}$。若这些伴随映射都是弱同伦等价，称之为 **$\Omega$ 谱**。由第十四章的立方体模型可将环路空间的同伦群识别为原空间高一次的同伦群。因而对 $\Omega$ 谱，稳定同伦群在满足次数条件的任一层同伦群中计算。

带基点空间 $X$ 的悬挂预谱各层为 $\Sigma^jX$，结构映射由定义给出，稳定化后记作 $\Sigma^\infty X$。$X=S^0$ 时所得为球谱 $\mathbb S$，前面的计算就是 $\pi_k(\mathbb S)=0$ 当 $k<0$、$\pi_0(\mathbb S)=\mathbb Z$。球面预谱的零层结构伴随映射 $S^0\to\Omega S^1$ 不是弱同伦等价：$\Omega S^1$ 有由整数标记的道路分支。稳定化时可换成一个 $\Omega$ 谱模型。

## 15.3 余纤维和 Moore 谱

**外部输入定理 15.2（谱的稳定计算规则）**　在谱的稳定范畴中，每个序列预谱可由 $\Omega$ 谱表示稳定同伦类型，悬挂是等价，且球谱是谱楔积的单位。第 $k$ 次稳定同伦群由 $\Sigma^k\mathbb S$ 出发的稳定同伦类表示。余纤维序列 $A\to B\to C\to\Sigma A$ 给出稳定同伦群的长正合列。悬挂谱函子保持带基点空间的同伦余纤维和楔和 $\vee$。对带基点 CW 复形有 $\Sigma^\infty(X\wedge Y)\simeq\Sigma^\infty X\wedge\Sigma^\infty Y$，而与任意谱 $E$ 作谱楔积保持谱的余纤维序列。对阿贝尔群 $A$，存在 Eilenberg–Mac Lane 谱 $HA$，其第零稳定同伦群为 $A$，其余次数为零。本章把这些构造作为稳定范畴输入，据此计算余纤维的稳定同伦群。 [May, *A Concise Course in Algebraic Topology*, 最后一章 §§6–7](https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf#page=239) · [Math Library《范畴论》第 20 章](https://github.com/glenzli/math-library/blob/0decbf8f465562ab9b288fe4ae53bd0e64c90e66/books/category-theory/20_stable_infinity_categories_and_spectra.md)

对整数 $m\ge2$，取球谱上的 $m$ 倍恒等态射，其余纤维记作 $M_m$，称为 Moore 谱。长正合列在次数零给出

$$
\mathbb Z\xrightarrow{m}\mathbb Z\longrightarrow
\pi_0(M_m)\longrightarrow\pi_{-1}(\mathbb S)=0.
$$

所以 $\pi_0(M_m)=\mathbb Z/m$。同一正合列向低次逐项检查，知 $\pi_k(M_m)=0$ 当 $k<0$。这个计算只需要球谱的零次及负次信息。

在任意次数 $k$，同一正合列给出
$$
0\to\operatorname{coker}(m:\pi_k\mathbb S\to\pi_k\mathbb S)
\to\pi_k(M_m)\to\ker(m:\pi_{k-1}\mathbb S\to\pi_{k-1}\mathbb S)\to0 .
$$
首项来自球谱同伦群映入余纤维的像，末项来自连接态射的像。两端都被 $m$ 消去，所以 $\pi_k(M_m)$ 被 $m^2$ 消去：对任一元素先乘 $m$，所得已在左项中，再乘 $m$ 即为零。这里给出了不依赖于球谱正次同伦群结构的消去界。

若改为先与 $H\mathbb Z$ 作谱楔积，则序列成为

$$
H\mathbb Z\xrightarrow{m}H\mathbb Z\longrightarrow H\mathbb Z\wedge M_m
\longrightarrow\Sigma H\mathbb Z.
$$

$H\mathbb Z$ 只在零次有同伦群，由长正合列得

$$
\pi_k(H\mathbb Z\wedge M_m)=
\begin{cases}
\mathbb Z/m,& k=0,\\
0,& k\ne0.
\end{cases}
$$

特别地，次数 $1$ 的项等于乘 $m$ 在 $\mathbb Z$ 上的核，所以也为零。该计算将普通整系数同调识别为与指定系数谱的楔积的稳定同伦群。下一章将用任意谱重复这一做法，并由有限骨架过滤构造谱序列。

## 练习

<div data-mb-exercise="spectra-sphere-stable-range">

**练习 15.1**　取 $k=3$。根据 Freudenthal 定理，给出一个显式的 $\ell$ 下界，使 $\pi_{\ell+3}(S^\ell)\to\pi_{\ell+4}(S^{\ell+1})$ 肯定是同构，并说明为什么这个范围足以计算稳定群。

</div>

<div data-mb-exercise="spectra-moore-field">

**练习 15.2**　固定素数 $p$ 与 $m\ge 2$。分别在 $p\mid m$ 和 $p\nmid m$ 时计算 $\pi_k(H\mathbb F_p\wedge M_m)$ 在各个次数的值。

</div>

[查看第十五章解答](SOLUTIONS.md#第十五章)
