# 第十六章　类群 theta 级数与一个三次式的模形式

[上一章](15_frobenius_and_artin_local_factors.md)从 $T^3-T-1$ 的根构造了一个二维复表示 $\rho$。同一个分裂域里有二次子域 $K=\mathbb Q(\sqrt{-23})$，而 $L/K$ 的群只有三个元素。这个 $3$ 还会在另一处出现：$K$ 的理想分成三个理想类。高斯整数的 theta 级数只要数一张格子；这里按类分开数，再把两个 theta 级数相减，会得到一个非零的权 $1$ 尖点形式。

## 16.1 这个二次域的三个理想类

令 $\omega=(1+\sqrt{-23})/2$，则 $\omega^2-\omega+6=0$，$\mathcal O_K=\mathbb Z[\omega]$。可以直接检查这个整数基：将 $K$ 中的数写作 $(u+v\sqrt{-23})/2$，其中 $u,v\in\mathbb Q$。若它是代数整数，则迹 $u$ 与范数 $(u^2+23v^2)/4$ 都为整数。因此 $23v^2$ 是整数；因 $23$ 平方自由，把 $v$ 写成最简分数可知 $v\in\mathbb Z$。由范数为整数又得 $u,v$ 同奇偶。这样的元素恰写成 $x+y\omega$，并反过来满足一个首一整系数二次方程。其元素范数为
$$
N_{K/\mathbb Q}(x+y\omega)=x^2+xy+6y^2=(x+y/2)^2+23y^2/4.
$$
因此单位恰为 $\pm1$：单位范数必须为 $1$，当 $y\ne0$ 时范数至少 $23/4$；当 $y=0$ 时范数为 $x^2$。基 $(1,\omega)$ 的判别式为 $(\omega-\overline\omega)^2=-23$。

**外部输入 16.1（理想算术与 Minkowski 界）。** 数域整数环的非零整理想唯一分解为素理想的乘积，非零分式理想（乘以某个非零整数后成为非零整理想的 $K$ 内 $mathcal O_K$ 子模）在理想乘法下组成群。非零整理想 $I$ 的范数为 $N(I)=|\mathcal O_K/I|$，它保持乘积，主理想 $(\alpha)$ 的范数为 $|N_{K/\mathbb Q}(\alpha)|$。将非零分式理想按相差一个非零主分式理想来归类，所得商群称为理想类群，记为 $\mathrm{Cl}(K)$。对判别式为 $D<0$ 的虚二次域，每个理想类都有范数不超过 $2\sqrt{|D|}/\pi$ 的整理想代表。见 [J. S. Milne，*Algebraic Number Theory*，定理 3.29、命题 4.1–4.2 与定理 4.3](https://www.jmilne.org/math/CourseNotes/ANT301.pdf#page=71)。这些结果分别提供下文用到的理想逆、范数计算和有限范围；这里不重证它们的一般形式。

**命题 16.2（类数为三）。** 写 $\mathfrak p=(2,\omega)$、$\mathfrak q=(3,\omega)$，上划线表示对理想中的元素取共轭。则
$$
(2)=\mathfrak p\overline{\mathfrak p},\qquad
(3)=\mathfrak q\overline{\mathfrak q},\qquad
(\omega)=\mathfrak p\mathfrak q.
$$
$\mathrm{Cl}(K)$ 恰由 $1,[\mathfrak p],[\mathfrak p]^{-1}$ 三个不同的类组成。

**证明。** $\omega$ 的多项式 $T^2-T+6$ 在模 $2$ 与模 $3$ 下都分解为 $T(T-1)$。对这两个素数中的任一个 $p$，商 $\mathcal O_K/(p)$ 同构于 $\mathbb F_p[T]/(T(T-1))$，它由在 $0,1$ 处取值同构于 $\mathbb F_p\times\mathbb F_p$。两条素理想分别为 $(p,\omega)$ 与 $(p,\omega-1)$，两者共轭且范数均为 $p$。它们互素，乘积等于交，正是 $(p)$。这证明前两个等式。又 $\omega\in\mathfrak p\cap\mathfrak q$，而这两个素理想也互素，所以 $(\omega)\subseteq\mathfrak p\mathfrak q$；两边范数均为 $6$，故包含必为等号。

Minkowski 界给出 $2\sqrt{23}/\pi<4$，所以只需考察范数 $1,2,3$ 的理想。范数为 $2$ 或 $3$ 的理想的商是相应的素域，故它就是上面已经列出的相应素数处的一个素理想。关系 $(\omega)=\mathfrak p\mathfrak q$ 给出 $[\mathfrak q]=[\mathfrak p]^{-1}$，故至多有 $1,[\mathfrak p],[\mathfrak p]^{-1}$ 三类。范数为 $2$ 的元素不存在，因为 $y\ne0$ 时范数至少 $23/4$，而 $y=0$ 时是平方；所以 $[\mathfrak p]\ne1$。同样，范数为 $4$ 的元素只有 $\pm2$。若 $\mathfrak p^2$ 为主理想，它就必须等于 $(2)$；但 $(2)=\mathfrak p\overline{\mathfrak p}$，由唯一分解且两素理想不同，这是不可能的。故 $[\mathfrak p]^2\ne1$，三个类皆不同。

## 16.2 数格点时怎样区分理想类

在 $R=\mathcal O_K$ 的格子中，元素范数是二次型
$$
Q_0(x,y)=x^2+xy+6y^2.
$$
而 $\mathfrak p=(2,\omega)$ 作为整数格子，恰由 $2,\omega$ 生成：在 $\mathcal O_K/\mathfrak p$ 中，$x+y\omega$ 的类就是 $x\bmod2$。对其中元素，把范数除以格子所对应的理想范数 $2$，得到
$$
Q_1(x,y)=\frac{N_{K/\mathbb Q}(2x+y\omega)}2=2x^2+xy+3y^2.
$$
两者都是正定整系数二次型。记 $q=e^{2\pi iz}$，$z\in\mathbb H$；对这样的 $Q$ 定义 $\Theta_Q(z)=\sum_{(x,y)\in\mathbb Z^2}q^{Q(x,y)}$。正定性给出 $Q(x,y)\ge c(x^2+y^2)$，其中 $c>0$ 可取为实单位圆上的最小值。故和式在上半平面紧集上一致绝对收敛，并且全纯。每个 $\Theta_Q$ 的常数项都来自零向量，等于 $1$。

**命题 16.3（由理想类计算 Fourier 系数）。** 取 $\zeta=e^{2\pi i/3}$，定义理想类群特征标 $\psi$，令 $\psi([\mathfrak p])=\zeta$。设
$$
F(z)=\frac{\Theta_{Q_0}(z)-\Theta_{Q_1}(z)}2=\sum_{n\ge1}a_nq^n.
$$
那么对每个正整数 $n$，
$$
a_n=\sum_{\substack{J\subseteq\mathcal O_K,\ J\ne(0)\\N(J)=n}}\psi([J]).
$$
特别地 $a_1=1$。

**证明。** 先取任何非零整理想 $I$。对非零 $\alpha\in I$，置 $J=(\alpha)I^{-1}$，这是整理想，因为 $(\alpha)\subseteq I$；它的类为 $[I]^{-1}$，范数为 $N_{K/\mathbb Q}(\alpha)/N(I)$。反过来，若 $J$ 是在类 $[I]^{-1}$ 里的整理想，则 $JI$ 为主理想 $(\alpha)$，且由 $JI\subseteq I$ 知 $\alpha\in I$。由于生成同一主理想的两个非零生成元相差单位，而单位恰为 $\pm1$，同一个 $J$ 恰对应两个相反的 $\alpha$。

于是 $[q^n]\Theta_{Q_0}$ 是范数 $n$ 且在主类中的理想个数的两倍；$[q^n]\Theta_{Q_1}$ 是范数 $n$ 且在 $[\mathfrak p]^{-1}$ 类中的理想个数的两倍。共轭保范数，并将 $[\mathfrak p]$ 与 $[\mathfrak p]^{-1}$ 交换：这在生成元上由 $(2)=\mathfrak p\overline{\mathfrak p}$ 得出，进而在整个类群上成立。因此两个非主类的理想个数相等。若等量均记为 $b$，主类个数记为 $a$，则两 theta 级数差的一半给出 $a-b$，而类特征标加权给出 $a+\zeta b+\zeta^2b=a-b$。范数 $1$ 的理想只有单位理想，故 $a_1=1$。

## 16.3 为什么就是权一的尖点形式

令 $\Gamma_0(23)=\{\begin{pmatrix}a&b\\ c&d\end{pmatrix}\in\mathrm{SL}_2(\mathbb Z):23\mid c\}$，$\chi_{-23}$ 是判别式 $-23$ 对应的二次 Dirichlet 特征标，即模 $23$ 的 Legendre 特征标。与定义 12.4 一样，称 $f$ 为权 $1$、特征标 $\chi_{-23}$ 的模形式，需要 $f|_1\gamma=\chi_{-23}(d)f$，且在每个尖点的局部指数坐标中全纯。对任意 $\sigma\in\mathrm{SL}_2(\mathbb Z)$，因为 $\sigma T^{23}\sigma^{-1}\equiv I\pmod{23}$ 且特征标为 $1$，$f|_1\sigma$ 有周期 $23$，可以用坐标 $e^{2\pi iz/23}$ 检查尖点。若各处的常数项都为零，则 $f$ 为尖点形式。

**外部输入定理 16.4（二元 theta 的变换）。** 若正定二元整系数二次型写作 $Q(v)=v^{\mathsf T}Av/2$，其中 $A$ 为对称整数矩阵且对角元偶，令 $N$ 为使 $NA^{-1}$ 也是对角元偶的整数矩阵的最小正整数，$D=-\det A$。Hecke–Schoenberg 的 theta 定理给出 $\Gamma_0(N)$ 上的权 $1$、特征标 $\chi_D$ 的变换律。若 $Q^*(v)=v^{\mathsf T}NA^{-1}v/2$，同一输入的 Poisson 变换公式给出
$$
\Theta_Q\!\left(-\frac1{Nz}\right)=-i\sqrt N\,z\,\Theta_{Q^*}(z).
$$
见 [Zagier，*Elliptic Modular Forms and Their Applications*，§3.2，Hecke–Schoenberg 定理及其后的 Poisson 变换式](https://www.its.caltech.edu/~matilde/Zagier123ModularForms.pdf#page=32)。这里只调用变换公式，下面单独检查尖点处是否消失。

**命题 16.5（级别 $23$ 的非零尖点形式）。** 命题 16.3 的 $F$ 属于 $S_1(\Gamma_0(23),\chi_{-23})$，即上述权 $1$、特征标 $\chi_{-23}$ 的尖点形式空间。

**证明。** $Q_0,Q_1$ 的矩阵分别为
$$
A_0=\begin{pmatrix}2&1\\1&12\end{pmatrix},\qquad
A_1=\begin{pmatrix}4&1\\1&6\end{pmatrix}.
$$
两者行列式均为 $23$。逆矩阵的非对角元为 $-1/23$，所以使逆矩阵变成整数矩阵的正整数必被 $23$ 整除；取 $23$ 时，对角元也恰为偶数。因此两个二次型的级别都是 $23$，外部输入 16.4 给出两个 theta 级数相同的权与特征标。这里 $ad\equiv1\pmod{23}$，二次特征标在 $a,d$ 上取值相同，所以无论用左上角还是右下角，变换式一致。

该群只有两个尖点。事实上，对既约分数 $a/c$，若 $23\mid c$，用 Bézout 等式将 $(a,c)$ 补为 $\Gamma_0(23)$ 中矩阵的第一列，就将 $\infty$ 送到 $a/c$。若 $23\nmid c$，因 $\gcd(c,23a)=1$，可取整数 $u,m$ 使 $uc-23ma=1$；矩阵 $\begin{pmatrix}u&a\\23m&c\end{pmatrix}$ 将 $0$ 送到 $a/c$。两轨道不同：若一个 $\Gamma_0(23)$ 矩阵将 $\infty$ 送到 $0$，它的左上角必为零，行列式为 $1$ 又迫使左下角为 $\pm1$，与 $23$ 的整除条件冲突。

在 $\infty$，两个 theta 级数的常数项抵消。对 $0$，取 $S=\begin{pmatrix}0&-1\\1&0\end{pmatrix}$。两个 $Q_j^*$ 分别等于 $Q_j(-y,x)$，这只是整数对的双射，故 $\Theta_{Q_j^*}=\Theta_{Q_j}$。在外部输入的反演公式中代入 $z/23$ 再除以 $z$，得到
$$
(F|_1 S)(z)=-\frac{i}{\sqrt{23}}F(z/23).
$$
右边在 $e^{2\pi i z/23}=0$ 的常数项也为零。换用同一个尖点的其他矩阵代表，只会左乘群元素、右乘固定 $\infty$ 的 $\pm T^m$，所以不会改变全纯性或常数项消失的结论。由命题 16.3 的 $a_1=1$，$F$ 非零。

## 16.4 分裂域为什么认识这三个理想类

**外部输入定理 16.6（Hilbert 类域）。** 对虚二次域 $K$，在选定代数闭包中存在最大的处处非分歧有限阿贝尔扩张 $H/K$，称为 Hilbert 类域。其群经 Artin 同态与 $\mathrm{Cl}(K)$ 同构；这个同构将任何非零素理想 $\mathfrak r$ 的类送到 $H/K$ 中的算术 Frobenius。见 [MIT 18.785 *Number Theory I*，第 22 讲的 Artin 互反律与 §22.6](https://math.mit.edu/classes/18.785/2019fa/LectureNotes22.pdf)。这里只用模数为 $1$ 的情形，不推出一般的类域论。

**命题 16.7（本例的 Hilbert 类域）。** 第十五章的 $L$ 正是 $K=\mathbb Q(\sqrt{-23})$ 的 Hilbert 类域。对任何 $\mathfrak P$ 位于有理素数 $23$ 上方，$L/\mathbb Q$ 的惯性群由一个换位生成，且分解群等于这个惯性群。

**证明。** 由命题 15.1，$L/K$ 的伽罗瓦群为 $A_3$，所以它是三次阿贝尔扩张。对 $p\ne23$，$L/\mathbb Q$ 的惯性群平凡，故 $L/K$ 的惯性群也平凡：对于同一个上方素理想，后者的定义就是前者与 $\operatorname{Gal}(L/K)$ 的交。

在 $23$ 上方，$g(T)\equiv (T-10)^2(T-3)\pmod{23}$，直接展开即可验证。将三个根化到任一 $\mathfrak P\mid23$ 的剩余域，恰有一个化为 $3$，两个化为 $10$。由惯性群定义，它可至多交换化为 $10$ 的两个根。因此惯性群嵌入一个由换位生成的二阶群，并与 $A_3$ 交平凡。于是 $L/K$ 在 $23$ 上方也非分歧。$K$ 无实嵌入，不再有实位的分歧问题。由外部输入 16.6，$L$ 包含在 Hilbert 类域内；而命题 16.2 给出类数恰为 $3$，所以两者的次数相同，必为同一扩张。

此外，$\sqrt{-23}=2\omega-1$ 的元素范数为 $23$；故 $\mathfrak r=(\sqrt{-23})$ 的范数为 $23$，是素理想，且 $(23)=\mathfrak r^2$。把这个等式扩张到 $\mathcal O_L$，可知 $\mathfrak P$ 在 $(23)\mathcal O_L$ 中的指数是正偶数。按外部输入 15.2，惯性群的阶等于该指数，因而上述上界强制 $|I_{\mathfrak P}|=2$。$D_{\mathfrak P}$ 正规化 $I_{\mathfrak P}$，而 $S_3$ 中正规化一个换位生成的子群的元素只可能固定该换位，即固定被交换的二元集合，故也仅有那两个元素。因此 $D_{\mathfrak P}=I_{\mathfrak P}$。

## 16.5 两个方向给出同一批局部因子

**定理 16.8（一个完整算出的权一对应）。** 对 $\Re s>1$，命题 16.3 所定义的 $F(z)=\sum_{n\ge1}a_nq^n$ 满足
$$
L(F,s):=\sum_{n\ge1}a_n n^{-s}
=L(\rho,s)=\frac{\zeta_E(s)}{\zeta(s)},
\qquad E=\mathbb Q(\alpha),\quad \alpha^3-\alpha-1=0.
$$
这里的 Artin 乘积和两个 zeta 乘积都含 $23$ 处的有限 Euler 因子。

**证明。** 由命题 16.3，
$$
L(F,s)=\sum_{J\ne(0)}\psi([J])N(J)^{-s}
=\prod_{\mathfrak q}\left(1-\psi([\mathfrak q])N(\mathfrak q)^{-s}\right)^{-1},
$$
其中和遍历非零整理想，乘积遍历非零素理想。理由是素理想分解唯一，且 $\psi$ 乘法。对每个有理素数 $p$，$K$ 中至多有两个素理想位于其上，且它们的范数至少为 $p$：这由 $\mathcal O_K/(p)\simeq\mathbb F_p[T]/(T^2-T+6)$ 得到。将各几何级数取绝对值后，有限乘积一致由 $\prod_{p}(1-p^{-\Re s})^{-2}=\zeta(\Re s)^2$ 控制，故整理想和绝对收敛，等式成立。

现在令 $X=p^{-s}$，把同一个 $p$ 上方的因子归并。

- 若 $p\ne23$ 在 $K$ 中惰性，唯一的素理想是主理想 $(p)$，范数为 $p^2$，所以因子为 $(1-X^2)^{-1}$。在 $L/\mathbb Q$ 的 Frobenius 限制到 $K$ 时，它在二次剩余域上作非平凡作用，故在 $S_3$ 中为奇置换，即换位。这正是命题 15.6 中的同一个因子。
- 若 $p\ne23$ 在 $K$ 中分裂成 $\mathfrak q\overline{\mathfrak q}$，两个理想的范数均为 $p$、理想类互逆。取 $L$ 中位于 $\mathfrak q$ 上方的素理想。由于 $\mathfrak q$ 的剩余域是 $\mathbb F_p$，此处 $L/K$ 与 $L/\mathbb Q$ 的 Frobenius 都在剩余域上取 $p$ 次幂；两者均非分歧，故是同一个元素。外部输入 16.6 和命题 16.7 将它与 $[\mathfrak q]$ 对应起来。若 $[\mathfrak q]=1$，Frobenius 为恒等，两个理想因子合为 $(1-X)^{-2}$；否则它是三循环，两个理想类的特征标值为 $\zeta,\zeta^2$，因子为 $((1-\zeta X)(1-\zeta^2 X))^{-1}=(1+X+X^2)^{-1}$。再次与命题 15.6 一致。
- 当 $p=23$，唯一上方素理想 $\mathfrak r$ 为主理想，范数为 $23$，故得到 $(1-X)^{-1}$。Artin 一侧由命题 16.7 得到 $D_{\mathfrak P}/I_{\mathfrak P}=1$，所以 Frobenius 在不变空间上作用为恒等。一个换位在标准表示中的特征值是 $1,-1$，惯性不变空间为一维，因此 Artin 因子同样是 $(1-X)^{-1}$。

这证明了第一个等号，且没有遗漏分歧素数。第二个等号在 $p\ne23$ 处已经由命题 15.8 证明。在 $23$ 处，$\mathcal O_E=\mathbb Z[\alpha]$，而 $(T-10)^2(T-3)$ 告诉我们 $\mathcal O_E/(23)$ 有两个极大理想，各自剩余域为 $\mathbb F_{23}$：平方的因子仍只有一个极大理想。因此 $\zeta_E$ 在此的因子为 $(1-X)^{-2}$，除以 $\zeta$ 的 $(1-X)^{-1}$，所得也为 $(1-X)^{-1}$。

这个例子可与 [Zagier 同文 §4.3，命题 14 及其后关于三次域的讨论](https://www.its.caltech.edu/~matilde/Zagier123ModularForms.pdf#page=43) 对照。证明能完成，是因为标准表示限制到三阶阿贝尔子群后可由两个一维特征值读出，类域论把这两个值变成理想类的权，而二元 theta 变换给出模形式。它没有把任意二维表示都变成模形式。

## 习题

[查看本章题解](SOLUTIONS.md#第十六章)

<div data-mb-exercise="ch16-ex01">

**练习 16.1**　直接证明 $(\omega-2)=\mathfrak p^3$。要说明 $\overline{\mathfrak p}$ 为什么不出现，以及范数怎样决定指数。

</div>

<div data-mb-exercise="ch16-ex02">

**练习 16.2**　分别用配方法限制坐标范围，列出 $\Theta_{Q_0}$ 与 $\Theta_{Q_1}$ 从常数项到 $q^9$ 的所有非零项，计算 $F$ 在这个范围的系数。与上一章从 $2,3$ 处 Euler 因子得到的系数核对。

</div>

<div data-mb-exercise="ch16-ex03">

**练习 16.3**　不先分解三次式，用二次域中的理想算术证明 $a_5=0$、$a_{59}=2$。提示：$\omega$ 的最小多项式在模 $5$ 的判别式不是平方，而 $N_{K/\mathbb Q}(5+2\omega)=59$。这两种答案分别预言三次式的什么分解类型？

</div>

<div data-mb-exercise="ch16-ex04">

**练习 16.4**　证明对每个 $n\ge1$ 有 $a_{23n}=a_n$，给出一个整理想之间的双射证明。解释为什么这不意味着 $23$ 处惯性群平凡。

</div>

<div data-mb-exercise="ch16-ex05">

**练习 16.5**　令 $\Phi(t)=F(it/\sqrt{23})$（$t>0$）。用 $\Theta_{Q_j}$ 的反演式证明 $\Phi(1/t)=t\Phi(t)$，并证明
$$
\Lambda(F,s)=\left(\frac{\sqrt{23}}{2\pi}\right)^s\Gamma(s)L(F,s)
$$
能延拓为整函数，满足 $\Lambda(F,s)=\Lambda(F,1-s)$。指出[第十二章](12_gaussian_theta_and_euler_factors.md)的反演积分有有理项，而这里没有的原因。

</div>
