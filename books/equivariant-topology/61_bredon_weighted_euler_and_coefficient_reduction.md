# 第六十一章　带系数的 Bredon Euler 量与素数约化

第三十六章把有限等变复形的 Euler 量写成 Burnside 环中的单纯形轨道交错和。Bredon 链群的按轨道系数公式表明，这个 Burnside 环元素还可以通过不同的系数维数函数得到各种普通整数 Euler 量。它们虽然不依赖微分的具体矩阵，却不能据此恢复各次同调的大小。本章建立带系数的 Euler 公式，并对逐轨道自由整数系数研究模素数约化时的同调维数变化：挠元会成对增加相邻次数的模素数维数，而交错 Euler 量保持不变。这样可准确区分稳定的 Euler 计数与易受挠群影响的次数分布。

## 61.1　轨道权重与 Euler 量

设有限无反转 $G$-复形 $X$，协变系数系统 $N$ 取有限维 $k$-向量空间，$k$ 为任意域。记
$$
\beta_n(X;N)=\dim_k H_n^G(X;N),
\qquad
\chi_N(X)=\sum_{n\ge0}(-1)^n\beta_n(X;N).
\tag{61.1}
$$
由于有限复形与有限维系数，和只包含有限项。

**定理 61.1（带系数 Euler–Poincaré 公式）。** 对上述条件成立
$$
\chi_N(X)=\sum_{n\ge0}(-1)^n
\sum_{\sigma\in G\backslash X_n}\dim_k N(G/K_\sigma).
\tag{61.2}
$$
若把 Burnside 环基 $[G/H]$ 上的函数 $\lambda_N([G/H])=\dim_kN(G/H)$ 线性延拓为加法群同态 $\lambda_N:A(G)\to\mathbb Z$，则
$$
\chi_N(X)=\lambda_N(\chi^G(X)).
\tag{61.3}
$$

**证明。** 对有限维向量空间链复形 $C_*$，边界群 $B_n$、闭链群 $Z_n$ 满足 $\dim C_n=\dim Z_n+\dim B_{n-1}$、$\dim Z_n=\dim H_n+\dim B_n$。所以
$$
\dim C_n=\dim H_n+\dim B_n+\dim B_{n-1}.
$$
关于 $n$ 取交错和，两个边界项的和相消（边界群仅有限次非零），故链群与同调群的交错维数相同。命题 56.4 给 $\dim C_n^G(X;N)=\sum_{\sigma}\dim N(G/K_\sigma)$，从而得 (61.2)。
若 $K$ 与 $H$ 共轭，两个轨道同构，系数函子将它们送到同构向量空间，所以维数只依赖子群的共轭类，从而 $\lambda_N$ 在 Burnside 环的加法基上良定义。第三十六章的 $\chi^G(X)$ 按同样的单纯形轨道作交错和，代入 $\lambda_N$ 便得 (61.3)。证毕。

这里只得到加法群同态，一般不能声称 $\lambda_N$ 保持 Burnside 环乘法。除非系数维数函数另外满足对有限 $G$ 集乘积的相乘相容性，否则乘法没有依据。

**推论 61.2（相对及并的 Euler 加法）。** 对不变子复形 $A\subset X$ 有 $\chi_N(X)=\chi_N(A)+\chi_N(X,A)$；对不变子复形并 $X=A\cup B$，有
$$
\chi_N(X)=\chi_N(A)+\chi_N(B)-\chi_N(A\cap B).
\tag{61.4}
$$

**证明。** 相对 Bredon 链群按不在 $A$ 内的轨道胞腔计算，故链群维数逐次满足相对加法，对其取交错和及 Euler–Poincaré 即得第一式。对于并，单纯形轨道若在两部分都出现则恰在交中，故带权计数也满足普通并的容斥，逐维取交错和即得 (61.4)。等价地，也可从命题 59.1 的逐次分裂短正合以及张量保持该分裂得到第二式。证毕。

## 61.2　逐轨道自由整数系数与换基域

令 $N$ 为协变整数系数系统，且每个对象的取值为有限生成自由阿贝尔群。给素数 $p$，定义新协变系数 $N_p$，逐对象取模 $p$ 张量 $N_p(o)=N(o)\otimes\mathbb F_p$，箭头同样张量。令 $N_{\mathbb Q}$ 用同法取有理系数。

**命题 61.3（链级约化与换域）。** 对 $R=\mathbb F_p$ 或 $\mathbb Q$ 有自然链同构
$$
C_*^G(X;N_R)\cong C_*^G(X;N)\otimes_{\mathbb Z}R.
\tag{61.5}
$$

**证明。** 在固定链与协变系数的平衡张量中，映射 $[x\otimes(y\otimes r)]\mapsto[x\otimes y]\otimes r$ 双线性且保持所有轨道关系 (56.2)，因此下降为自然同态。反向将 $([x\otimes y],r)$ 送到 $[x\otimes(y\otimes r)]$，同样保整数线性关系与所有平衡关系，故得到反向同态。这两个映射在生成元上互逆，且都仅改变系数位置，不改变固定链边界，所以为链同构。证毕。

由命题 56.4，整数 Bredon 链群是有限个自由阿贝尔群直和，每次仍有限生成自由。因此可把第五十七章的普通链泛系数序列应用于这些 Bredon 链复形，而不是仅仅应用于诱导系数的固定空间链。

## 61.3　素数模约化的挠元计数

记整数 Bredon 同调的分解为
$$
H_n^G(X;N)\cong
\mathbb Z^{r_n}\oplus\bigoplus_{i=1}^{s_n}\mathbb Z/d_{n,i}\mathbb Z,
\qquad d_{n,i}\ge2.
\tag{61.6}
$$
对给定素数 $p$，令 $t_n(p)$ 为这些挠元循环因子中阶被 $p$ 整除的个数（约定 $t_{-1}(p)=0$）。这与分解选择无关，因为它等于挠子群中被 $p$ 杀死的元素在 $\mathbb F_p$ 上的维数。

**定理 61.4（模素数 Betti 数公式）。** 有
$$
\dim_{\mathbb Q}H_n^G(X;N_{\mathbb Q})=r_n,
$$
$$
\dim_{\mathbb F_p}H_n^G(X;N_p)
=r_n+t_n(p)+t_{n-1}(p).
\tag{61.7}
$$

**证明。** 利用命题 61.3 和自由链泛系数定理 57.3，可得自然短正合
$$
0\to H_n^G(X;N)\otimes R
\to H_n^G(X;N_R)
\to\operatorname{Tor}_1^{\mathbb Z}(H_{n-1}^G(X;N),R)\to0.
\tag{61.8}
$$
若 $R=\mathbb Q$，任何非零整数的乘法都是同构，故循环挠群的张量和 Tor 都为零，自由部分贡献恰为有理秩 $r_n$。
若 $R=\mathbb F_p$，一个循环挠因子 $\mathbb Z/d$ 的张量为 $\mathbb F_p/d\mathbb F_p$、Tor 为 $\mathbb F_p[d]$。若 $p\mid d$，乘 $d$ 为零，所以二者皆为一维；若 $p\nmid d$，乘 $d$ 可逆，所以两者皆为零。自由因子的张量给每个一维，Tor 为零。对 (61.8) 两边按有限维向量空间取维数，得到 (61.7)。证毕。

因此每个阶被 $p$ 整除的第 $n$ 次整数挠因子，都会向模 $p$ 的第 $n$ 次及第 $n+1$ 次分别贡献一个维数。这不是说模 $p$ 同调中存在自然划分成这些份额；短正合给的是维数等式，而具体分裂选择一般不自然。

**推论 61.5（Euler 量不受素数选择影响）。** 在同一自由整数轨道系数系统的约化下，
$$
\sum_n(-1)^n\dim_{\mathbb F_p}H_n^G(X;N_p)
=\sum_n(-1)^n r_n
=\sum_n(-1)^n\dim_{\mathbb Q}H_n^G(X;N_{\mathbb Q}).
\tag{61.9}
$$

**证明。** 把 (61.7) 的模素数公式作交错和。因为 $t_n(p)$ 仅有限次非零，且 $t_{-1}=0$，有
$$
\sum_n(-1)^nt_n(p)+\sum_n(-1)^nt_{n-1}(p)=0.
$$
故只剩 $\sum_n(-1)^nr_n$，与有理公式相同。也可由定理 61.1，逐轨道自由系数换有理数或模素数都保持维数等于原秩，所以链群 Euler 量相等。证毕。

## 61.4　小复形中的挠元现象

仍取反射圆周，使自由与全固定轨道的协变整数系数均为 $\mathbb Z$，协变箭头为乘非零整数 $k$。由例 56.5，
$$
H_0^G\cong\mathbb Z\oplus\mathbb Z/|k|,\quad H_1^G=0.
$$
有理同调的零、一次维数分别为一、零。若 $p\mid k$，则模素数边界 $z\mapsto(-kz,kz)$ 变为零，因此零、一次维数分别为二、一；若 $p\nmid k$，边界单射而秩为一，维数仍为一、零。两种情况的 Euler 量都为一，与 (61.9) 相符。这个例子说明同一个 Burnside Euler 计数以及同一组轨道系数秩，并不足以确定整系数挠群；实际边界映射的整数信息不可忽略。

## 习题

<div data-mb-exercise="ch61-ex01" data-mb-answer="ch61-ex01-answer">

**习题 61.1。** 设有限等变胞腔图 $X$ 仅有两个全群固定顶点和两个自由一维胞腔轨道，每条边均连接这两个顶点（允许平行边）。给每条边加入各自的中点，就得到无反转的有限单纯复形；每个原自由边轨道的细分新增一个自由顶点轨道和一个自由边轨道，二者的 Euler 贡献相消。取有限维协变系数，固定对象维数为三、自由对象维数为二，计算带系数 Euler 量。

</div>

<div data-mb-exercise="ch61-ex02" data-mb-answer="ch61-ex02-answer">

**习题 61.2。** 若某固定自由整数系数的 Bredon 同调只在零次为 $\mathbb Z^2\oplus\mathbb Z/6$、一次为 $\mathbb Z/4$，求模二的各次 Betti 数与 Euler 量。

</div>

<div data-mb-exercise="ch61-ex03" data-mb-answer="ch61-ex03-answer">

**习题 61.3。** 对习题 61.2 改成模三，计算次数分布，比较两个素数下的 Euler 量。

</div>

<div data-mb-exercise="ch61-ex04" data-mb-answer="ch61-ex04-answer">

**习题 61.4。** 反射圆例中取 $k=12$，求模二、三、五的零、一次 Bredon 同调维数。

</div>

<div data-mb-exercise="ch61-ex05" data-mb-answer="ch61-ex05-answer">

**习题 61.5。** 假定已知所有有理 Betti 数与某素数的所有模素数 Betti 数，说明如何递归恢复每次数 $t_n(p)$，并解释该数据为何一般无法区分 $\mathbb Z/p$ 与 $\mathbb Z/p^2$。

</div>

[查看本章题解](SOLUTIONS.md#第六十一章)
