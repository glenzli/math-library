# 第五十六章　一般圆分整数环：互素判别式如何保证张量整基

前一章已解决每一个素数幂圆分域的整环与判别式。一个一般正整数可以拆成互素的素数幂之积，但要从各个子域的整数环推出合成域的整数环，不能简单地认为代数整数环总与张量积相容。关键在于这些素数幂域的判别式恰好互素：将任意合成域的代数整数先沿一个方向取相对迹，便约束其系数分母只能含另一子域判别式的素因子；沿反方向取迹又得到另一条分母约束，互素性迫使所有系数都是整数。本章先证明一般圆分多项式不可约，确保互素圆分域的次数相乘，然后严密完成这种双向取迹论证，得到所有圆分整数环与统一判别式公式。

## 56.1 一般圆分多项式的不可约性

对任意整数 $n\ge1$，定义 $\Phi_n(T)$ 为根恰为全部本原 $n$ 次单位根的首一多项式。所有 $n$ 次单位根按自己的确切阶数分类，给出
$$
 T^n-1=\prod_{d\mid n}\Phi_d(T),\qquad \deg\Phi_n=\varphi(n),
 \tag{56.1}
$$
其中 $\varphi(n)$ 为 Euler 函数。依 $n$ 从小到大归纳，这些 $\Phi_n$ 全部属于 $\mathbb Z[T]$：假设真因子对应多项式已是首一整数多项式，令其乘积除 $T^n-1$，由复根分类知余式为零；同时首一带余除法保证所得商与余式均具有整数系数，故 $\Phi_n$ 的整数性成立。

**定理。** 对每个 $n$，$\Phi_n$ 在 $\mathbb Q[T]$ 中不可约。

**证明。** 令 $\zeta$ 为某一本原 $n$ 次单位根，$f$ 为其首一最小多项式。因为 $\zeta$ 是代数整数，$f$ 的系数为整数（或由 Gauss 引理及 $\Phi_n$ 首一整数性得到）；而且 $f\mid\Phi_n$。任取不整除 $n$ 的素数 $p$。若 $\zeta^p$ 不是 $f$ 的根，因为它仍为本原 $n$ 次单位根，记其首一最小多项式为 $g$，则 $g\ne f$，且两者都为 $\Phi_n$ 的不可约因子。由于 $g(\zeta^p)=0$，有 $f(T)\mid g(T^p)$（在有理系数环）；首一除法使这也是整数多项式的整除。

将等式模 $p$ 化简。在特征 $p$ 中有
$$
 \overline{g(T^p)}=\overline g(T)^p .
$$
因此 $\bar f$ 整除 $\bar g^p$。两者模化简后仍保持各自首项系数和次数，而 $\bar f$ 次数为正，故任取它的一个非平凡不可约因子（在 $\mathbb F_p[T]$ 中），必也整除 $\bar g$。从而 $\bar f\bar g$ 含有一个平方因子。另一方面 $f,g$ 原先是在特征零下的不同不可约因子，因此 $fg\mid\Phi_n\mid T^n-1$（这些整除也在整数环中成立）。模 $p$ 后得 $\bar f\bar g\mid T^n-1$，这将迫使后者有平方因子。但是它的形式导数为 $nT^{n-1}$，由于 $p\nmid n$ 且 $T^n-1$ 与 $T$ 互素，它与导数互素，故为平方自由多项式，矛盾。

所以每个不整除 $n$ 的素数的幂作用 $\zeta\mapsto\zeta^p$ 都将 $f$ 的本原根送到 $f$ 的另一根。同一论证可从 $f$ 的任意本原根出发，因为它的最小多项式仍为 $f$。而任意模 $n$ 的单位指数可取一个与 $n$ 互素的正整数代表，其素因子都不整除 $n$；反复应用上述结论，所有本原 $n$ 次单位根 $\zeta^a$ 都是 $f$ 的根。故 $f=\Phi_n$，证毕。

因而一般圆分域 $K_n=\mathbb Q(\zeta_n)$ 的次数为 $\varphi(n)$，且是 Galois 扩张，自同构由 $\zeta_n\mapsto\zeta_n^a$（$a$ 遍历模 $n$ 单位）全部给出。特别当 $m,n$ 互素时，$K_mK_n=K_{mn}$：从 $\zeta_{mn}$ 可取幂得到 $\zeta_m,\zeta_n$；反过来因为存在整数 $u,v$ 满足 $un+vm=1$，有
$$
 \zeta_m^u\zeta_n^v=\zeta_{mn}.
$$
这里选用相容的复单位根 $\zeta_j=\exp(2\pi i/j)$。又由中国剩余定理，$\varphi(mn)=\varphi(m)\varphi(n)$，所以合成域次数恰为两个次数之积。

## 56.2 互素判别式的张量整基引理

设 $K,L$ 是同一代数闭包中的数域，$E=KL$ 为合成域，次数满足
$$
 [E:\mathbb Q]=[K:\mathbb Q][L:\mathbb Q].
 \tag{56.2}
$$
设两域的整基分别为 $a_1,\ldots,a_r$ 与 $b_1,\ldots,b_s$，其中 $r=[K:\mathbb Q],s=[L:\mathbb Q]$。那么所有 $a_i b_j$ 是 $E$ 的有理数基：它们的有理张成空间包含 $K,L$（因单位元素各为基的有理线性组合），且由分配律及两域的乘法封闭性，它本身是有限维含一的子代数。它无零因子，任意非零元素的乘法映射为有限维线性注入，故满射，存在逆元，所以该子代数确为 $E$。由 (56.2)，其 $rs$ 个生成向量恰是基。

**定理（互素判别式整基引理）。** 在条件 (56.2) 下，若整数 $\operatorname{disc}(K)$、$\operatorname{disc}(L)$ 的最大公因数绝对值为一，则
$$
 \boxed{\mathcal O_E=\bigoplus_{i=1}^r\bigoplus_{j=1}^s
                           \mathbb Z\,a_i b_j,}
 \tag{56.3}
$$
并且
$$
 \operatorname{disc}(E)=\operatorname{disc}(K)^s
                             \operatorname{disc}(L)^r .
 \tag{56.4}
$$

**证明。** 整数环的包含关系 $a_i b_j\in\mathcal O_E$ 显然成立。只需证明任意 $\alpha\in\mathcal O_E$ 的基系数都是整数。设
$$
 \alpha=\sum_{i,j}c_{ij}a_i b_j,\qquad c_{ij}\in\mathbb Q.
$$
先将 $\alpha$ 当作 $K$-线性组合，写成 $\sum_j x_j b_j$，其中 $x_j=\sum_i c_{ij}a_i\in K$。由次数乘法关系，$b_j$ 同时是 $E/K$ 的一组基。对于 $b\in L$，乘以 $b$ 在 $L/\mathbb Q$ 的这组基上的矩阵与乘以 $b$ 在 $E/K$ 相同，因为有理矩阵条目在扩大基域后仍给同一个关系。故
$$
 \operatorname{Tr}_{E/K}(b)=\operatorname{Tr}_{L/\mathbb Q}(b).
 \tag{56.5}
$$
对每个 $j$，$\alpha b_j$ 为代数整数，所以相对迹 $\operatorname{Tr}_{E/K}(\alpha b_j)$ 属于 $\mathcal O_K$。这里用到相对迹是所有 $K$-嵌入到代数闭包的共轭之和：这些共轭均为代数整数，和是 $K$ 中的代数整数。于是列出关系
$$
 \operatorname{Tr}_{E/K}(\alpha b_i)
 =\sum_{j=1}^s x_j\operatorname{Tr}_{L/\mathbb Q}(b_i b_j).
$$
右边系数矩阵为 $L$ 整基的迹矩阵，行列式 $d_L=\operatorname{disc}(L)$。伴随矩阵为整数矩阵，所以 $d_L x_j\in\mathcal O_K$。既然 $a_i$ 是整基，唯一展开给出
$$
 d_L c_{ij}\in\mathbb Z.
$$
同样交换 $K,L$ 的角色，由对 $L$ 取相对迹得到
$d_K c_{ij}\in\mathbb Z$，其中 $d_K=\operatorname{disc}(K)$。由于两个固定整数互素，存在整数 $u,v$ 使 $u d_K+v d_L=1$，因而
$$
 c_{ij}=u(d_Kc_{ij})+v(d_Lc_{ij})\in\mathbb Z .
$$
这就证明了整基公式 (56.3)。

对于判别式，任意两个基元素的迹配对为
$$
 \begin{aligned}
 \operatorname{Tr}_{E/\mathbb Q}(a_i b_j a_{i'}b_{j'})
 &=\operatorname{Tr}_{K/\mathbb Q}
       \big(a_ia_{i'}\operatorname{Tr}_{E/K}(b_jb_{j'})\big)\\
 &=\operatorname{Tr}_{K/\mathbb Q}(a_i a_{i'})
   \operatorname{Tr}_{L/\mathbb Q}(b_jb_{j'}).
 \end{aligned}
$$
所以 $E$ 的整基迹矩阵是两域迹矩阵的 Kronecker 积。由于矩阵 $A,B$ 的 Kronecker 积行列式为 $(\det A)^s(\det B)^r$（可在复数域中三角化后观察对角条目的两两乘积），即得 (56.4)。证毕。

这一论证说明了互素判别式条件为何不是形式上的便利假设：只有这样，来自两侧独立相对迹的分母限制才能相交为整数格。若两个判别式拥有公共素因子，则这种证明只保证基系数的分母整除它们的最大公因数，并不足以推出整基。

## 56.3 任意圆分域的整数环

**定理。** 对任意正整数 $n$，
$$
 \boxed{\mathcal O_{\mathbb Q(\zeta_n)}=\mathbb Z[\zeta_n].}
 \tag{56.6}
$$

**证明。** 当 $n=1$ 时 $\zeta_1=1$，结论为 $\mathcal O_{\mathbb Q}=\mathbb Z$。对于 $n>1$，写素因子分解
$$
 n=P_1P_2\cdots P_t,\qquad P_i=p_i^{e_i},
$$
其中 $p_i$ 互不相同。由[上一章](55_prime_power_cyclotomic_integer_rings_and_discriminants.md)的素数幂结论，对每个 $P_i$，$\mathcal O_{K_{P_i}}=\mathbb Z[\zeta_{P_i}]$，判别式的绝对值为 $p_i$ 的幂。

现在对素因子个数归纳：若 $m=P_1\cdots P_j$ 对应圆分域已知整数环为 $\mathbb Z[\zeta_m]$，且其判别式只含素因子 $p_1,\ldots,p_j$，则令 $n'=P_{j+1}$。它与 $m$ 互素，所以 $K_mK_{n'}=K_{mn'}$，并且次数相乘，满足整基引理的次数条件。两域判别式互素，因为新的素数与以前全部素数不同。于是合成域整数环由两域整基的乘积组成，恰等于
$$
 \mathbb Z[\zeta_m,\zeta_{n'}].
$$
由于 $\zeta_m=\zeta_{mn'}^{n'}$、$\zeta_{n'}=\zeta_{mn'}^m$，并可用 Bezout 组合表达 $\zeta_{mn'}=\zeta_m^u\zeta_{n'}^v$，其中负幂也在这些单位根的整数环内（它们是有限阶单位），所以这个环就是 $\mathbb Z[\zeta_{mn'}]$。同时合成域判别式按式 (56.4) 相乘，仍只含所预期的素因子。由归纳得最终结论。证毕。

## 56.4 圆分域的统一判别式公式

记 $N=\varphi(n)$。对于每个 $P_i=p_i^{e_i}$，设 $N_i=\varphi(P_i)$。素数幂域的判别式绝对值为
$$
 |d_i|=p_i^{e_iN_i-p_i^{e_i-1}},\qquad
 N_i=p_i^{e_i-1}(p_i-1).
$$
按照互素判别式张量公式，在合成域 $K_n$ 的判别式中，单个 $d_i$ 被升至其余全部次数的乘积 $N/N_i$ 次幂。因此素数 $p_i$ 的最终指数为
$$
 (e_iN_i-p_i^{e_i-1})\frac{N}{N_i}
   =e_iN-\frac{N}{p_i-1}.
$$
由此得到
$$
 \boxed{
 |\operatorname{disc} K_n|
 =\frac{n^{\varphi(n)}}{\displaystyle\prod_{p\mid n}p^{\varphi(n)/(p-1)}}.
 }
 \tag{56.7}
$$
当 $n=1$ 时乘积为空，$\varphi(1)=1$，公式给一；当 $n=2$ 时也给一，与 $K_1=K_2=\mathbb Q$ 相符。

若 $n>2$，本原 $n$ 次单位根都不为实数，故 $K_n$ 没有实嵌入，$N$ 个嵌入组成 $N/2$ 对复共轭。判别式的符号为 $(-1)^{N/2}$：选择任一有理数基，并将嵌入值矩阵中每对共轭行转换成其实部与虚部，转换行列式的平方贡献一个负号，具体而言两行由实部行与虚部行借助矩阵
$\begin{pmatrix}1&i\\1&-i\end{pmatrix}$ 得到，该矩阵行列式为 $-2i$，平方为 $-4$。全部共轭对贡献 $(-1)^{N/2}$，其余实矩阵行列式的平方为正。从而式 (56.7) 乘以该符号即得实际的域判别式。

例如 $n=15$，$N=\varphi(15)=8$。两个素因子分别为三、五，所以
$$
 |\operatorname{disc}K_{15}|
 =\frac{15^8}{3^{8/2}5^{8/4}}=3^4 5^6 ,
$$
符号为 $(-1)^4=1$，故实际判别式也是 $3^4 5^6$。这也可由 $K_3,K_5$ 的互素判别式分别为 $-3,5^3$、次数分别为二与四，计算 $(-3)^4(5^3)^2$ 核对。

统一公式是由局部素数幂整数环、全局互素判别式引理及一般圆分不可约性三条路径组合得到的，因而它真正计算的是已经证明整基情况下的域判别式，而不是仅对某个未验证的幂基求行列式。

## 习题

<div data-mb-exercise="ch56-ex01">

为什么在一般圆分不可约性证明中需要所选素数 $p$ 不整除 $n$？给出 $p\mid n$ 时模 $p$ 多项式 $T^n-1$ 可能产生平方因子的一个具体例子。

</div>

<div data-mb-exercise="ch56-ex02">

证明 $K_8K_3=K_{24}$，核对三个域的次数。用互素判别式整基引理写出 $K_{24}$ 的一组整基，给出一个完整的乘积基列表形式。

</div>

<div data-mb-exercise="ch56-ex03">

设某个合成域满足 (56.2)，且两个子域判别式分别为 $-7$ 和 $13$。若某个代数整数的乘积基系数为 $c\in\mathbb Q$，已知 $7c,13c$ 都为整数，直接用 Bezout 等式证明 $c$ 为整数。

</div>

<div data-mb-exercise="ch56-ex04">

计算 $n=20$ 的圆分域次数、实际判别式以及整数环，并用素数幂因子 $4,5$ 的判别式张量公式核对。

</div>

<div data-mb-exercise="ch56-ex05">

取 $n=45$，分别写出其每个素因子在圆分域判别式中的指数，确定判别式符号，并核对该域没有实嵌入。

</div>
