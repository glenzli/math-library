# 第十五章　Frobenius 置换与 Artin 局部因子

在模 $2$ 的世界里，$T^3-T-1$ 没有根；在模 $5$ 的世界里，它恰好有一个根。这两个回答不只是两个计数。第一个说，三个根要在一个三次扩域中才会全部出现；第二个说，有一个根已经在原来的域中，另两个还要等到二次扩域。把“要等几次”解释成置换的循环长度，再把置换写成线性算子，就可以在数论一侧构造二次 Euler 分母。

## 15.1 一个只有三种循环的例子

记 $g(T)=T^3-T-1$，取三个复根 $\alpha_1,\alpha_2,\alpha_3$，令 $L=\mathbb Q(\alpha_1,\alpha_2,\alpha_3)$ 为它的分裂域，即在 $\mathbb C$ 中含全部根的最小子域。取任一根 $\alpha$，记 $E=\mathbb Q(\alpha)$。这里的伽罗瓦群 $G=\operatorname{Gal}(L/\mathbb Q)$ 是 $L$ 的固定 $\mathbb Q$ 的域自同构群；每个元素置换三个根，而且若固定全部根，就固定整个 $L$。

**命题 15.1（三次域、分裂域与二次子域）。** 多项式 $g$ 在 $\mathbb Q$ 上不可约，判别式为 $-23$，且 $G=S_3$（通过在三个根上的作用来识别）。二次域 $K=\mathbb Q(\sqrt{-23})$ 在 $L$ 中，$\operatorname{Gal}(L/K)=A_3$，即所有偶置换组成的阶 $3$ 子群。

**证明。** 若三次多项式可约，它有有理根。由有理根判据，这里只能是 $1,-1$，但 $g(1)=g(-1)=-1$。所以不可约，且三个根相异，因为特征零下不可约多项式与它的非零导数互素。

令 $\delta=\prod_{i<j}(\alpha_i-\alpha_j)$。由 $g'(\alpha_i)=\prod_{j\ne i}(\alpha_i-\alpha_j)$，有 $\prod_i g'(\alpha_i)=-\delta^2$。为算这个积，在基 $(1,\alpha,\alpha^2)$ 下，将乘以 $g'(\alpha)=3\alpha^2-1$ 写成矩阵。利用 $\alpha^3=\alpha+1$，其矩阵和行列式为
$$
\begin{pmatrix}
-1&3&0\\
0&2&3\\
3&0&2
\end{pmatrix},
\qquad -4+27=23.
$$
把该线性算子扩张到 $\mathbb C$ 后，环 $\mathbb C[T]/(g)$ 可通过在三个根处取值识别为 $\mathbb C^3$。这个识别由三根相异及多项式中国剩余定理得到。乘法算子此时是对角矩阵，三个对角元就是 $g'(\alpha_i)$。故判别式 $\delta^2=-23$。

由不可约性和有限伽罗瓦理论，$G$ 在三个根上的作用传递，所以它的阶为 $3$ 的倍数。$\delta$ 经一个置换作用会乘上该置换的符号；若 $G$ 只有偶置换，则 $\delta$ 被整个群固定，因而在 $\mathbb Q$ 中，与 $\delta^2=-23$ 矛盾。于是 $G\subseteq S_3$ 含奇置换且阶能被 $3$ 整除，只能是 $S_3$。最后，恰有偶置换固定 $\delta$，所以 $\operatorname{Gal}(L/\mathbb Q(\delta))=A_3$，而 $\mathbb Q(\delta)=K$。

## 15.2 从有限域上移回分裂域

数域 $M$ 的整数环 $\mathcal O_M$ 由 $M$ 中满足某个整系数首一多项式的元素组成。给定 $\mathcal O_M$ 的非零素理想 $\mathfrak p$，商 $\mathcal O_M/\mathfrak p$ 是有限域，称为剩余域。若 $\mathfrak P$ 是 $\mathcal O_L$ 的素理想且 $\mathfrak P\cap\mathcal O_M=\mathfrak p$，就说 $\mathfrak P$ 位于 $\mathfrak p$ 上方。

**外部输入定理 15.2（分解群、惯性群与剩余域）。** 设 $L/M$ 是数域的有限伽罗瓦扩张，$\mathfrak P$ 位于 $\mathfrak p$ 上方。定义 $D_{\mathfrak P}$ 为保留 $\mathfrak P$ 的自同构组成的子群，称为分解群；定义 $I_{\mathfrak P}$ 为其中在 $\mathcal O_L/\mathfrak P$ 上作用为恒等的子群，称为惯性群。剩余域上的作用给出同构
$$
D_{\mathfrak P}/I_{\mathfrak P}\ \simeq\
\operatorname{Gal}\bigl((\mathcal O_L/\mathfrak P)/(\mathcal O_M/\mathfrak p)\bigr).
$$
$I_{\mathfrak P}$ 的阶是分歧指数，即 $\mathfrak P$ 在 $\mathfrak p\mathcal O_L$ 分解中的幂次。分歧指数为 $1$ 时称为非分歧。位于同一 $\mathfrak p$ 之上的素理想被伽罗瓦群传递地置换。见 [J. S. Milne，*Algebraic Number Theory*，第 8 章 “Decomposition groups” 及命题 8.11](https://www.jmilne.org/math/CourseNotes/ANT301.pdf)。本书在这里调用整数环的素理想分解与剩余域的对应，不重证局部化部分。

剩余域扩张的伽罗瓦群由 $x\mapsto x^{N\mathfrak p}$ 生成，其中 $N\mathfrak p=|\mathcal O_M/\mathfrak p|$。它在商群 $D_{\mathfrak P}/I_{\mathfrak P}$ 中的原像称为算术 Frobenius（作为商群元素）。若 $I_{\mathfrak P}$ 平凡，这就是 $D_{\mathfrak P}$ 的唯一元素。换一个位于同一 $\mathfrak p$ 上方的素理想，会把它换成伽罗瓦群里的共轭元素。

**命题 15.3（模 $p$ 的因子次数就是循环长度）。** 对上述 $L/\mathbb Q$ 和素数 $p\ne23$，$p$ 非分歧。将 $g$ 在 $\mathbb F_p[T]$ 中分解为不同的首一不可约因子，若其次数为 $d_1,\ldots,d_r$，则 $\operatorname{Frob}_p$ 在三个根上的循环长度为 $d_1,\ldots,d_r$。

**证明。** 根都是代数整数。取 $L$ 中一个位于 $p$ 上方的 $\mathfrak P$，将三个根化到剩余域。它们仍互不相同：若某个根差的剩余类为零，则其积的平方 $\delta^2=-23$ 也在 $\mathfrak P$ 中，这与 $\mathfrak P\cap\mathbb Z=(p)$ 且 $p\ne23$ 矛盾。因此任何惯性元素若置换三个根，只能把每个根送到自己，惯性群为平凡群。

由外部输入 15.2，$\operatorname{Frob}_p$ 化到剩余域后恰为 $x\mapsto x^p$。对 $\mathbb F_p$ 上次数为 $d$ 的不可约多项式，它任一根生成 $\mathbb F_{p^d}$，在 $p$ 次幂映射下的最小周期恰为 $d$：若在第 $m$ 次迭代已固定该根，则它所在的生成域也逐点固定，迫使 $d\mid m$。而迭代 $d$ 次确实固定整个域。因此每个不同的不可约因子恰给出一个长度等于其次数的循环。这个论证是 [Milne，§8 定理 8.23 所述 Dedekind 循环类型判据](https://www.jmilne.org/math/CourseNotes/ANT301.pdf#page=146) 在本例的应用。

## 15.3 从循环到二次分母

**定义 15.4（置换表示与标准表示）。** 将 $G=S_3$ 作用在 $\mathbb C^3$ 的基 $e_1,e_2,e_3$ 上，令 $\sigma e_j=e_{\sigma(j)}$。这是一个三维置换表示。直线 $\mathbb C(e_1+e_2+e_3)$ 上的作用为恒等，而
$$
W=\{(x_1,x_2,x_3)\in\mathbb C^3:x_1+x_2+x_3=0\}
$$
也不变。它们的交为零且维数之和为 $3$，所以置换表示是平凡表示和 $W$ 的直和。记 $G$ 在 $W$ 上的二维表示为 $\rho$。

**定义 15.5（有限处 Artin 因子）。** 对有限伽罗瓦扩张 $L/\mathbb Q$ 的有限维复表示 $V$，在素数 $p$ 上任选 $\mathfrak P\mid p$。令 $V^{I_{\mathfrak P}}$ 为惯性群固定的向量子空间。选 $\phi\in D_{\mathfrak P}$ 为算术 Frobenius 商群元素的代表，定义
$$
L_p(V,s)=\det\!\left(1-p^{-s}\phi\mid V^{I_{\mathfrak P}}\right)^{-1},\qquad
p^{-s}=\exp(-s\log p).
$$
上式在分母非零处有定义，并给出关于 $p^{-s}$ 的一个有理函数。若惯性群平凡，便在整个 $V$ 上取行列式；若不变空间为零，行列式约定为 $1$。由于 $I_{\mathfrak P}$ 在 $D_{\mathfrak P}$ 中正规，$D_{\mathfrak P}$ 保持该子空间。更换代表相差一个惯性元素，限制到该空间后作用相同。更换 $\mathfrak P$ 后由外部输入 15.2 得到共轭的作用与同构的不变空间，所以值也不改变。

有限群的每个元素都是有限阶算子，其特征值都是单位根。若 $\sigma=\Re s>1$，对任一这种特征值 $\lambda$ 有
$$
\sum_{r\ge1}\frac{|\lambda p^{-s}|^r}{r}\le\frac{p^{-\sigma}}{1-p^{-\sigma}}.
$$
对所有 $p$ 求和有限，因为 $1-p^{-\sigma}\ge1-2^{-\sigma}>0$，且 $\sum_p p^{-\sigma}\le\sum_{n\ge2}n^{-\sigma}<\infty$。所以用 $-\log(1-u)=\sum_{r\ge1}u^r/r$ 的幂级数定义各因子的对数，乘积 $L(V,s)=\prod_p L_p(V,s)$ 在 $\Re s>1$ 绝对收敛。这里只定义这个半平面的函数，不在此处证明一般的延拓定理。

**命题 15.6（三种二次分母）。** 对 $p\ne23$，记 $X=p^{-s}$。上面的标准表示有如下局部数据：

| $g$ 模 $p$ 的不可约因子次数 | 在 $W$ 上的特征值 | 迹 | $L_p(\rho,s)$ |
| --- | --- | --- | --- |
| $1,1,1$ | $1,1$ | $2$ | $(1-X)^{-2}$ |
| $1,2$ | $1,-1$ | $0$ | $(1-X^2)^{-1}$ |
| $3$ | $\zeta,\zeta^2$，$\zeta=e^{2\pi i/3}$ | $-1$ | $(1+X+X^2)^{-1}$ |

**证明。** 一个长度 $d$ 的循环在相应的 $d$ 个基向量上按圈移动，特征值恰是 $d$ 次单位根，所以行列式 $\det(1-X\sigma)$ 的贡献为 $1-X^d$。对整个置换表示，将各循环的因子相乘。再去掉恒等的那条直线，即除去一个 $1-X$，得到 $W$ 上的行列式。最后用 $1-X^3=(1-X)(1+X+X^2)$ 处理三次循环，取倒数便得表中局部因子。迹由相应特征值相加得到。

**例题 15.7（从模 $2$、模 $5$ 读出局部因子）。** 在 $\mathbb F_2$ 中，$g(0)=g(1)=1$，所以三次式不可约，给出三循环；局部因子为 $(1+X+X^2)^{-1}$。在 $\mathbb F_5$ 中，
$$
g(T)=(T-2)(T^2+2T+3).
$$
后一个因子的判别式为 $4-12\equiv2\pmod5$，不是平方，所以得到一次和二次两个因子，局部因子为 $(1-X^2)^{-1}$。注意：在后一情形，$g$ 有一个根，但迹是零；原因是置换表示在三维空间中的迹是固定点数，去掉平凡直线以后须再减一。

## 15.4 一个三次域的 zeta 因子从哪里来

对上一节的 $E=\mathbb Q(\alpha)$，整数环恰为 $\mathbb Z[\alpha]$。事实上，整数环是秩 $3$ 的自由 $\mathbb Z$ 模；将 $(1,\alpha,\alpha^2)$ 表成一组整数环基的整数线性组合，坐标矩阵的行列式的绝对值就是指数 $[\mathcal O_E:\mathbb Z[\alpha]]$。判别式是迹配对矩阵的行列式，换基使它乘上该指数的平方。因此
$$
-23=[\mathcal O_E:\mathbb Z[\alpha]]^2\,\operatorname{disc}(E).
$$
整数环的判别式为整数，而 $23$ 无平方因子，故指数为 $1$。所用的整数基事实可见 [Milne，§2 例 2.36 及其上文的指数判别式公式](https://www.jmilne.org/math/CourseNotes/ANT301.pdf)。

**命题 15.8（三次域的非分歧 Euler 因子分解）。** 设 $\zeta_E^{(23)}(s)$ 表示 $E$ 的 Dedekind zeta Euler 乘积去掉 $23$ 上方的素理想所得的函数，即只保留因子 $(1-N\mathfrak q^{-s})^{-1}$（$\mathfrak q\nmid23$）。同样记 $\zeta^{(23)}(s)$ 为去掉 $23$ 因子的 Riemann zeta 乘积，$L^{(23)}(\rho,s)$ 为去掉 $23$ 因子的 Artin 乘积。则在 $\Re s>1$，
$$
\zeta_E^{(23)}(s)=\zeta^{(23)}(s)L^{(23)}(\rho,s).
$$

**证明。** 对 $p\ne23$，由 $\mathcal O_E=\mathbb Z[\alpha]$ 有 $\mathcal O_E/(p)\simeq\mathbb F_p[T]/(g)$。因 $g$ 的模 $p$ 因子互异，中国剩余定理将此商环写成各不可约因子所给的有限域的乘积。素理想是投影到其中一个域的核的原像，因此范数恰为 $p^{d_1},\ldots,p^{d_r}$。该处的 Dedekind zeta 因子应为 $\prod_j(1-X^{d_j})^{-1}$。另一方面，命题 15.6 的行列式计算说明，这个乘积是三维置换表示的因子，分解成平凡部分的 $(1-X)^{-1}$ 和标准部分的 $L_p(\rho,s)$。在所有 $p\ne23$ 处相乘即得结论；绝对收敛用与定义 15.5 相同的估计，因为每个 $p$ 的 $d_j$ 都是正整数且因子不超过三个。$p=23$ 不能从互异因子判据读取，本命题不包含它。

由此，三次式的根数、其分裂域中的二维表示、以及三次域的 zeta 因子，已经在每个非分歧素数处对上了。[下一章](16_class_group_theta_and_the_cubic.md)会从另一个方向构造同一组系数，使它们出现在一个实际的权 $1$ 尖点形式里。

## 习题

[查看本章题解](SOLUTIONS.md#第十五章)

<div data-mb-exercise="ch15-ex01">

**练习 15.1**　证明标准表示 $W$ 作为 $S_3$ 的复表示不可约，而限制到 $A_3$ 后分裂为两个一维表示。提示：用三循环的两个不同特征值，以及换位对三循环的共轭作用。

</div>

<div data-mb-exercise="ch15-ex02">

**练习 15.2**　求 $g(T)=T^3-T-1$ 在模 $3,7,59$ 下的不可约因子次数，并写出 $\rho$ 在这三个素数处的 Euler 因子。模 $59$ 时，可从根 $4$ 开始分解。

</div>

<div data-mb-exercise="ch15-ex03">

**练习 15.3**　对 $p\ne23$，记 $N_r$ 为 $g$ 在 $\mathbb F_{p^r}$ 中不同根的个数。证明 $\operatorname{tr}(\rho(\operatorname{Frob}_p)^r)=N_r-1$。计算命题 15.6 三种类型各自的 $(N_1,N_2,N_3)$。

</div>

<div data-mb-exercise="ch15-ex04">

**练习 15.4**　对奇素数 $p\ne23$，证明 $\det\rho(\operatorname{Frob}_p)=\left(\frac{-23}{p}\right)$。提示：使用命题 15.1 中的 $\delta$ 在剩余域里的 $p$ 次幂。拿 $p=5,7$ 作核对。

</div>

<div data-mb-exercise="ch15-ex05">

**练习 15.5**　把 $L^{(23)}(\rho,s)$ 展开为 Dirichlet 级数 $\sum_{n\ge1} b_n n^{-s}$。用 $2,3,5$ 处的因子求 $b_4,b_6,b_8,b_9,b_{10},b_{12},b_{25},b_{27}$，说明哪些零来自哪个局部因子。

</div>
