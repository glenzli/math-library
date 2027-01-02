# 第九章　总拉回与严格变换的交数

点爆破的例外曲线自交数为 $-1$。在该例外曲线上继续进行点爆破，其严格变换与新例外曲线相交，但其**总拉回**与新例外曲线的交数为零。两种结论分别对应严格变换与总拉回；后者保持原除子类的拉回关系。

光滑射影曲面的除子类具有整值对称双线性交数配对。每次点爆破在原配对的正交补中引入一个自交为负的例外类。迭代点爆破时，总拉回类形成正交分解，严格变换类则由各步中心处的重数确定。

## 9.1 局部交数的长度表示与对称性

设 $X$ 为光滑不可约复射影曲面。对不可约约化曲线 $C\subset X$，记 $\nu_C:\widehat C\to C$ 为正规化；$\widehat C$ 是光滑完备曲线。将其与包含映射复合，可将 $X$ 上的线丛拉到 $\widehat C$ 上。对除子 $D$ 定义
$$
D\cdot C=\deg_{\widehat C}\nu_C^*\bigl(\mathcal O_X(D)|_C\bigr),
$$
再对第二项按不可约曲线的系数线性延拓。度数是任一非零有理截面的各点阶数之和；两个截面之比是有理函数，其零极点总阶为零（也可对完备复曲线上的 $df/f$ 用留数定理）。张量积的度数相加，故交数对第一项也线性。当 $C$ 光滑时不需正规化，特别与第五章 $C^2=\deg\mathcal O_X(C)|_C$ 的自交定义一致。

**命题 9.1（交数的对称性）。** 若 $C,D$ 是不同的不可约约化曲线，则
$$
D\cdot C=\sum_{p\in C\cap D}
\operatorname{length}_{\mathcal O_{X,p}}
\mathcal O_{X,p}/(f_D,f_C), \tag{9.1}
$$
其中 $f_D,f_C$ 是相应的局部方程。由此交数对称，并且在两项上都只依赖除子的线性等价类。

**证明。** 两条不同的曲线在此没有共同分量，所以交集有限。把 $\mathcal O_X(D)$ 的截面 $1$ 拉到 $\widehat C$ 后不恒为零，且它是正则截面。在某个 $p\in C\cap D$，取一维局部整环 $A=\mathcal O_{C,p}$，取它在函数域中的正规化 $B$。这是有限的半局部 $A$-代数，对应正规化在 $p$ 上方的有限个点；$Q=B/A$ 是有限长度模，因为它有限且在一般点为零。令 $f=f_D|_C\in A$，非零。$f$ 在 $A,B$ 上乘法单射。对 $0\to A\to B\to Q\to0$ 施行乘法 $f$，取核与余核，得到
$$
0\longrightarrow \ker(f:Q\to Q)\longrightarrow A/fA
\longrightarrow B/fB\longrightarrow Q/fQ\longrightarrow0.
$$
$Q$ 是有限维复向量空间，线性映射的核和余核维数相同。因此 $A/fA$ 与 $B/fB$ 的复维数相同。后者是各正规化点相应离散赋值环的商的维数之和，也就是 $f$ 在这些点的消失阶之和。前者正是 $p$ 处式（9.1）的局部长度，因为 $A=\mathcal O_{X,p}/(f_C)$、所有闭点的剩余域都是 $\mathbb C$。把各 $p$ 相加就得到公式。

式（9.1）右边交换两个方程不变。自交项本来就是同一对象，故双线性延拓后交数对称。在线性等价的第一项中，差除子的线丛平凡，限制后度数为零；对第二项利用对称性，结论相同。故交数在 $\operatorname{Pic}(X)$ 上定义整值对称双线性配对。

若两条曲线光滑而横截，局部方程可作为一组参数，商仅为剩余域，交数贡献 $1$。对于不相交的曲线，和式为空，贡献为零。自交数由限制线丛的度数定义，不能以式（9.1）代入两个相同的曲线方程计算。

## 9.2 点爆破的 Picard 分解与交数配对

设 $b:Y\to X$ 是点 $p$ 的爆破，$E$ 是新例外曲线。记 $b_*C'=0$ 当 $C'=E$，而其他不可约曲线 $C'\subset Y$ 的推前为 $C=b(C')$，重数为一，因为离开 $E$ 的映射是同构。据此线性定义除子的推前。

**命题 9.2（投影公式）。** 对 $X$ 上的任意除子 $D$ 和 $Y$ 上的任意除子 $F$，
$$
(b^*D)\cdot F=D\cdot(b_*F). \tag{9.2}
$$
特别地，$(b^*D)\cdot E=0$，且 $(b^*D_1)\cdot(b^*D_2)=D_1\cdot D_2$。

**证明。** 只需检查第二项为不可约曲线。若为 $E$，线丛 $(b^*\mathcal O_X(D))|_E$ 是点 $p$ 处的纤维沿 $E$ 到该点的常值映射拉回所得的平凡线丛，度为零。否则，$C'$ 与其像 $C$ 在稠密开集同构，所以正规化是同一条光滑完备曲线：同函数域给出的双有理映射及其逆延拓到所有点，因为每个局部环是离散赋值环而目标完备；两个延拓在稠密开集互逆，因而处处互逆。在这条共同的正规化上，$b^*\mathcal O_X(D)$ 与 $\mathcal O_X(D)$ 的拉回相同，给出式（9.2）。最后在 $X\setminus\{p\}$ 上，除子 $b^*D_2$ 与 $D_2$ 一一对应，只有 $E$ 的分量会被推前成零，因此 $b_*b^*D_2=D_2$，代入即得另一条公式。

**定理 9.3（点爆破的 Picard 分解）。** 在上述条件下，
$$
\operatorname{Pic}(Y)=b^*\operatorname{Pic}(X)\ \oplus\ \mathbb Z[E],
\qquad
E^2=-1, \quad E\cdot b^*D=0. \tag{9.3}
$$

**证明。** 每个线丛由其一个非零有理截面给出除子代表。对 $Y$ 上的除子 $F$，令 $D=b_*F$。离开 $E$，$F$ 与 $b^*D$ 一致，因此 $F-b^*D$ 是 $E$ 的整数倍。这给出生成性。由第五章的两图法丛计算，$N_{E/Y}\simeq\mathcal O_{\mathbb P^1}(-1)$，故 $E^2=-1$，而正交来自命题 9.2。若 $b^*D+aE$ 线性等价于零，与 $E$ 相交便得 $-a=0$。由此 $b^*D=\operatorname{div}_Y(g)$，其中 $g$ 是两边公共函数域中的非零有理函数。把等式沿非例外曲线推前，得到 $D=\operatorname{div}_X(g)$：每条旧曲线及其严格变换的一般点上赋值一致，例外曲线不贡献任何新旧曲线。于是 $[D]=0$，直和得证。

**推论 9.4（严格变换的交数公式）。** 设原曲线 $C,D$ 在 $p$ 的重数分别为 $m_C,m_D$（不过中心记为零）。则
$$
\widetilde C^2=C^2-m_C^2,\qquad
\widetilde C\cdot\widetilde D=C\cdot D-m_Cm_D,\qquad
\widetilde C\cdot E=m_C. \tag{9.4}
$$

**证明。** 命题 8.2 给出 $\widetilde C=b^*C-m_C E$，对 $D$ 同样成立。用式（9.3）的正交分解展开两个乘积即可得到三式。若 $\widetilde C\cdot E=m_C$，这表明沿例外曲线的交重数之和等于 $m_C$，不是说一定出现 $m_C$ 个不同的点。

## 9.3 连续爆破的正交分解

设有 $r$ 次点爆破
$$
X_r\xrightarrow{b_r}X_{r-1}\longrightarrow\cdots
 \xrightarrow{b_2}X_1\xrightarrow{b_1}X_0,
$$
其中 $b_j$ 的中心在 $X_{j-1}$ 上，记为 $p_j$；在 $X_j$ 新出现的曲线记为 $E_j\subset X_j$。令 $b:X_r\to X_0$ 为复合投影。**用 $e_j$ 表示 $E_j$ 经后续各次投影总拉回到 $X_r$ 后的除子类**；若说 $E_j^{\mathrm{str}}$，则特指它在最终曲面上的严格变换。即使两个记号来自同一次爆破，它们在最终曲面上也可能不同。

**定理 9.5（任意点爆破链的配对）。** 上述各次的中心可以位于旧例外曲线上。仍有
$$
\begin{gathered}
\operatorname{Pic}(X_r)=b^*\operatorname{Pic}(X_0)\oplus
\bigoplus_{j=1}^r\mathbb Z e_j,\qquad
e_i\cdot e_j=
\begin{cases}-1&i=j,\\0&i\ne j,\end{cases}
\qquad b^*D\cdot e_j=0,\\
K_{X_r}=b^*K_{X_0}+\sum_{j=1}^r e_j,\qquad
K_{X_r}^2=K_{X_0}^2-r .
\end{gathered} \tag{9.5}
$$
若旧曲线 $C_0$ 在 $X_j$ 上的严格变换记为 $C_j$，令 $\mu_j=m_{p_j}(C_{j-1})$，则
$$
[C_r]=b^*[C_0]-\sum_{j=1}^r\mu_j e_j . \tag{9.6}
$$

**证明。** 在每一步，原来已有的类经总拉回后保持两两交数，由命题 9.2；新类与它们正交且平方 $-1$，由定理 9.3。逐步累加，得到前一行以及 Picard 直和分解。典范公式逐步代入定理 8.1，给出 $K$ 的表达；再展开平方，只有原平方及各个 $-1$ 留下。对曲线，在第 $j$ 步用命题 8.2 写
$[C_j]=b_j^*[C_{j-1}]-\mu_j[E_j]$，递推展开便是式（9.6）。此处 $\mu_j$ 为第 $j-1$ 步曲面上严格变换的中心重数，而非原平面曲线在固定点的重数。

**例题 9.6（两次点爆破的严格变换与总拉回）。** 在 $X_1$ 的例外曲线 $E_1$ 上取一点继续爆破，得到 $X_2$ 及新曲线 $E_2$。在 $X_2$ 上 $e_1=[E_1^{\mathrm{str}}]+e_2$、$e_2=[E_2]$。因此
$$
(E_1^{\mathrm{str}})^2=-2,\qquad
E_1^{\mathrm{str}}\cdot E_2=1,\qquad
e_1\cdot E_2=0 .
$$
前两个交数涉及旧例外曲线的严格变换，第三个交数涉及其总拉回。旧例外曲线在后续点爆破后仍为光滑射影直线，但自交未必为 $-1$。

## 9.4 射影平面爆破的交数公式

$\operatorname{Pic}(\mathbb P^2)$ 由直线类生成：每条不可约平面曲线由一个齐次方程 $F$ 给出，若次数为 $a$，就用 $F/\ell^a$ 的除子得到它与 $a$ 条直线线性等价。两条不同的直线只横截相交一次，故 $H^2=1$，这也说明直线类没有有限阶。现在在 $X_r$ 上用 $H$ 表示原直线类的总拉回。例如可以选一条避开所有中心在平面上的像的直线来代表它。于是
$$
\left(aH-\sum_j m_j e_j\right)\cdot
\left(a'H-\sum_j n_j e_j\right)
=aa'-\sum_j m_j n_j,\qquad
K_{X_r}=-3H+\sum_j e_j. \tag{9.7}
$$
左侧两组 $m_j,n_j$ 属于两个不同除子；只有当除子是某条曲线的严格变换时，才可将对应数据解释为那条曲线在各步中心的重数。式（9.7）给出除子类的交数，不判定任意整数类能否由曲线表示。第七章的二次 Cremona 变换改变了平面直线类与例外类的基，但没有改变公共爆破曲面上的交数配对；相应例题和习题分别涉及配对不变性与有效性。

关于点爆破时交数和典范类的变化，可对照 [Abhinav Kumar 的 MIT 代数曲面讲义，第 2–3 讲](https://ocw.mit.edu/courses/18-727-topics-in-algebraic-geometry-algebraic-surfaces-spring-2008/1ac4b82daa4485674ad67c21b5a49e7a_lect3.pdf)。

## 9.5 从一条负一曲线构造光滑收缩

第五章证明光滑点爆破的例外曲线满足 $E\simeq\mathbb P^1$、$E^2=-1$。反向的 Castelnuovo 判据要求构造一个仅收缩该曲线的线性系，并证明像点的局部环正则。余法丛 $\mathcal O_E(1)$ 的截面在这两个步骤中均起关键作用。

**定理 9.7（Castelnuovo 负一曲线收缩判据）。** 设 $S$ 为光滑整复射影曲面，$E\subset S$ 为闭整曲线。若 $E\simeq\mathbb P^1_{\mathbb C}$ 且 $E^2=-1$，则存在光滑整复射影曲面 $T$、一点 $p\in T$ 及态射 $c:S\to T$，使 $S\simeq\operatorname{Bl}_p T$、$c$ 为爆破投影，例外曲线恰是 $E$。反过来，光滑点爆破的例外曲线满足这两个条件。若一个到分离有限型复概形的态射将 $E$ 送到一点，就唯一地经 $c$ 因子化。因此这种收缩在唯一同构下确定。

**证明。** 取很充足除子 $A$，取足够高的倍数，使 $H^1(S,\mathcal O_S(A))=0$ 且 $d=A\cdot E\geq2$。这里使用 Serre 消失定理的射影情形。令 $D=A+dE$，则 $\mathcal O_E(D)\simeq\mathcal O_E$。对 $j=1,\ldots,d$，短正合列

$$
0\longrightarrow\mathcal O_S(A+(j-1)E)\longrightarrow
\mathcal O_S(A+jE)\longrightarrow\mathcal O_E(d-j)\longrightarrow0
$$

给出全部 $H^1(S,\mathcal O_S(A+jE))=0$，并使每一步限制到右项的零次截面满射。归纳用到 $H^1(\mathbb P^1,\mathcal O(d-j))=0$。于是可取 $\sigma_0\in H^0(S,\mathcal O_S(D))$ 使其限制到 $E$ 上处处非零。若 $s_E$ 是 $\mathcal O_S(E)$ 的除子截面，乘上 $s_E^d$ 的 $A$ 的截面在 $E$ 外无基点，故 $|D|$ 处处无基点。 [Stacks Project，射影上同调的 Serre 消失](https://stacks.math.columbia.edu/tag/01XO)

令 $\varphi:S\to Z\subset\mathbb P^N$ 为该线性系到其约化射影像的态射。$E$ 上所有截面都取常值，所以 $\varphi(E)$ 是一点 $z$。为确定 $z$ 外的态射，投影到由 $s_E^d H^0(S,\mathcal O_S(A))$ 对应的坐标。其共同零集在 $S$ 上恰是 $E$，故投影在 $Z\setminus\{z\}$ 上有定义。复合在 $S\setminus E$ 上是 $A$ 的闭嵌入限制，因而在 $Z\setminus\{z\}$ 上给出 $\varphi$ 的逆。具体地，投影的像位于 $A$ 的嵌入像中，这可由稠密开上成立和像的约化性检验。两个复合在稠密开为恒等，分离性使它们在所在定义域内为恒等。

对 $\varphi$ 取 Stein 分解 $S\xrightarrow{c}T\to Z$，其中 $c_*\mathcal O_S=\mathcal O_T$，第二态射有限，$T$ 正规且射影。此处 $T$ 的正规性也可从局部描述看出：$\varphi^{-1}(V)$ 的正则函数环，在公共函数域中是其中各正规局部环的交，故整闭。由于 $Z\setminus\{z\}$ 已与 $S\setminus E$ 同构，Stein 分解在该开集上与原态射一致。$c(E)$ 连通且位于 $z$ 的有限原像中，所以是单点 $p$，$c^{-1}(p)$ 的支撑恰为 $E$。 [Stacks Project，定理 37.53.4](https://stacks.math.columbia.edu/tag/03H0)

接着计算概形纤维。利用 $j=d-1$ 时的满射性，取 $\tau_1,\tau_2\in H^0(S,\mathcal O_S(D-E))$，使它们在 $E$ 上限制为 $\mathcal O_E(1)$ 的一组截面基。两个比值 $u_i=s_E\tau_i/\sigma_0$ 都是 $Z$ 在 $z$ 附近的坐标比值的线性组合，经有限映射给出 $T$ 在 $p$ 附近的正则函数。它们都在 $p$ 为零。在 $S$ 上，除去 $s_E$ 后的两个局部表达式 $\tau_i/\sigma_0$ 在 $E$ 上给出 $\mathcal O_E(-E)\simeq\mathcal O_E(1)$ 的基，且无公共零点。因此 $u_1,u_2$ 在 $E$ 附近生成 $I_E=\mathcal O_S(-E)$。反过来，$p$ 处的极大理想 $\mathfrak m$ 的拉回消失在约化曲线 $E$ 上，故

$$
\mathfrak m\,\mathcal O_S=I_E .
\tag{9.8}
$$

等式在 $E$ 外也成立，因为两边都是单位理想。

令 $E_n$ 由 $I_E^{n+1}$ 定义，$E_0=E$。对 $n\ge1$ 有

$$
0\longrightarrow I_E^n/I_E^{n+1}\simeq\mathcal O_E(n)
\longrightarrow\mathcal O_{E_n}\longrightarrow\mathcal O_{E_{n-1}}\longrightarrow0.
$$

取截面，右端满射仍成立，因为 $H^1(E,\mathcal O_E(n))=0$。形式函数定理在这里将 $\widehat{\mathcal O}_{T,p}$ 识别为 $\varprojlim_n H^0(E_n,\mathcal O_{E_n})$：$c$ 适当，$c_*\mathcal O_S=\mathcal O_T$，而 (9.8) 保证由 $\mathfrak m^{n+1}$ 定义的厚化就是 $E_n$。两个函数 $u_i$ 的一阶项是一组 $\mathcal O_E(1)$ 的截面基，所以它们的总次数 $n$ 的单项式是 $H^0(E,\mathcal O_E(n))$ 的基。由上述短正合列，从 $n=0$ 的 $\mathbb C$ 归纳可知

$$
\mathbb C[U_1,U_2]/(U_1,U_2)^{n+1}
\xrightarrow{\ U_i\mapsto u_i|_{E_n}\ }H^0(E_n,\mathcal O_{E_n})
$$

为同构：每一步商掉总次数 $n$ 的项后是上一步，核上的同构正是这组单项式基。取逆极限，得到 $\widehat{\mathcal O}_{T,p}\cong\mathbb C[[U_1,U_2]]$。故 $p$ 处的嵌入维数与局部维数同为二，$T$ 在该点光滑。$T$ 的其余部分已与 $S\setminus E$ 同构。 [Stacks Project，引理 30.20.7](https://stacks.math.columbia.edu/tag/02OD)

由 (9.8) 及第六章的爆破泛性质，$c$ 经过 $\operatorname{Bl}_p T$。$u_1,u_2$ 是 $p$ 的局部参数，它们在 $E$ 上的初项给出到爆破例外直线的同构。因而中间态射 $S\to\operatorname{Bl}_p T$ 在 $E$ 内外都是点纤维，适当且拟有限，所以有限。目标光滑，从有限双有理判据得它是同构。反向由第五章的法丛计算给出。 [适当拟有限态射](https://stacks.math.columbia.edu/tag/02LS) · [到正规的有限双有理态射](https://stacks.math.columbia.edu/tag/0AB1)

最后，若 $h:S\to V$ 将 $E$ 送到一点，在该像点选仿射邻域 $V_0$。因为 $c$ 适当，$T$ 中删去 $c(S\setminus h^{-1}(V_0))$ 后仍留下 $p$。在其中取仿射邻域 $U_0$，则 $h|_{c^{-1}U_0}$ 位于 $V_0$ 中，由函数环同态给出。等式 $c_*\mathcal O_S=\mathcal O_T$ 使该同态也定义 $U_0\to V_0$。在 $T\setminus\{p\}$ 用 $c$ 的同构定义 $h$ 的下降，重叠处与刚构造的态射一致。唯一性来自分离性和稠密开上的唯一性。将这个性质用于两个收缩态射，便得到互逆的唯一同构。$\square$ [Stacks Project，第 54.16 节](https://stacks.math.columbia.edu/tag/0C2I)

## 9.6 从任意曲面态射中找出第一条负一曲线

光滑曲面间的适当双有理态射可能收缩多条不可约曲线。其相对典范除子的支撑恰为被收缩的曲线。结合交数配对及 Hodge 指标定理，可确定其中存在一条满足 Castelnuovo 判据的曲线。

**定理 9.8（光滑曲面双有理态射的分解）。** 设 $f:S\to T$ 是光滑整复射影曲面间的适当双有理态射。则 $f$ 是有限次光滑点爆破投影的复合，中心允许无穷近。若 $f$ 不是同构，则在 $S$ 上至少有一条被 $f$ 收缩的负一曲线。爆破次数等于 $f$ 收缩的不可约曲线数，也等于 $K_T^2-K_S^2$。

**证明。** 适当双有理态射到光滑曲面时，目标有一个包含全部余维一点的开集，$f$ 在该开集之上为同构。可在目标的余维一局部离散赋值环上用适当性延拓有理逆，再将逆扩到该点的开邻域。于是例外像只含有限个点，正维纤维中只有有限条不可约曲线。 [Stacks Project，引理 33.17.3](https://stacks.math.columbia.edu/tag/0BFP)

拉回二形式给出线丛态射 $f^*\omega_T\to\omega_S$，因 $f$ 双有理而在一般点非零。其零除子 $R$ 满足 $K_S\sim f^*K_T+R$。对任一收缩至点的曲线 $C_i$，取该点的正则参数 $x,y$，在 $C_i$ 一般的光滑点附近以 $t=0$ 为 $C_i$ 的方程。写 $f^*x=t^a u$、$f^*y=t^b v$，其中 $a,b\ge1$，$u,v$ 在一般点可逆。求楔积时两个最低阶的 $dt$ 项的外积为零，剩余项至少有 $t^{a+b-1}$，故 $R$ 沿 $C_i$ 的系数 $r_i$ 严格为正。其他曲线的一般点在同构区域内，系数为零。因此 $R=\sum_i r_i C_i$。

取 $T$ 上很充足的除子 $H$，令 $L=f^*H$。$L^2=H^2>0$，因为可取两份避开有限个例外像点的超平面截面，在同构区域比较交数。$L\cdot C_i=0$，因为固定点处的线丛纤维沿 $C_i$ 拉回为平凡线丛。用 Hodge 指标定理，实数系数的数值除子类空间的交数型只有一个正方向，任何平方为正的类的正交补负定。若存在例外曲线，则 $R$ 与每个 $C_i$ 都是非零有效除子，与 $S$ 上的充足除子相交为正，故它们的数值类非零。得到 $R^2<0$ 和每个 $C_i^2<0$。因为 $R^2=\sum_i r_i(R\cdot C_i)$，有某个 $R\cdot C_i<0$。对这个 $C_i$，$f^*K_T\cdot C_i=0$，所以 $K_S\cdot C_i<0$。 [Harvard 代数几何讲义，曲面 Riemann–Roch 与 Hodge 指标](https://people.math.harvard.edu/~bejleri/teaching/math290fa20/math290_lecture2.pdf)

此处的 $C_i$ 事先未必光滑。对整曲线 $C_i$，由 $0\to\mathcal O_S(-C_i)\to\mathcal O_S\to\mathcal O_{C_i}\to0$ 和曲面 Riemann–Roch 的公式 $\chi(\mathcal O_S(D))=\chi(\mathcal O_S)+D\cdot(D-K_S)/2$，得

$$
2p_a(C_i)-2=C_i^2+K_S\cdot C_i.
$$

$p_a(C_i)=h^1(C_i,\mathcal O_{C_i})\ge0$，右边是两个负整数之和，所以两项只能同为 $-1$，并且 $p_a(C_i)=0$。由正规化的结构层短正合列，$p_a(C_i)$ 等于正规化的亏格加商层的总长度。两项均非负，故 $C_i$ 已正规，光滑且亏格零，即 $C_i\simeq\mathbb P^1_{\mathbb C}$。 [第十三章的正规化亏格差](13_arithmetic_genus_and_normalization_defect.md) · [Stacks Project，亏格零曲线](https://stacks.math.columbia.edu/tag/0C6L)

用定理 9.7 收缩这条负一曲线得到光滑射影曲面 $S'$。$f$ 在 $C_i$ 上为常值，故唯一分解为 $S\to S'\to T$。$S'\to T$ 仍适当双有理；它收缩的曲线与除 $C_i$ 外被 $f$ 收缩的曲线，按严格变换一一对应。迭代这一收缩过程，数目严格下降。收缩曲线数为零时，态射适当、拟有限且双有理，到光滑目标必为同构。于是得到所要求的爆破序列。每次收缩均使例外分量数减少一，而 $K^2$ 在收缩一条负一曲线后增加一，后者由定理 9.5。所以两个计数相等。$\square$ [Stacks Project，第 54.17 节](https://stacks.math.columbia.edu/tag/0C5Q)

例如回到例题 9.6，写 $B=E_1^{\mathrm{str}}=e_1-e_2$、$E=E_2=e_2$。复合态射的相对典范除子为 $R=e_1+e_2=B+2E$，所以

$$
K_{X_2}\cdot B=R\cdot B=-2+2=0,\qquad
K_{X_2}\cdot E=R\cdot E=1-2=-1.
$$

先收缩的是 $E$。因为 $B$ 与 $E$ 横截一次，收缩后 $B$ 的像自交为 $B^2+1=-1$，于是第二步再收缩它。若仅收缩 $B$ 且目标光滑，定理 9.8 会给一次光滑点爆破，而其唯一例外曲线必须自交 $-1$。因此能否将例外链中的某条曲线收缩至光滑点，须由当前曲面中的自交数判定。

## 9.7 双有理映射的共同爆破解消

**推论 9.9（光滑射影曲面的公共点爆破）。** 设 $h:S\dashrightarrow T$ 是光滑整复射影曲面间的双有理映射。存在光滑整复射影曲面 $W$ 与两个态射 $a:W\to S$、$b:W\to T$，均为有限次光滑点爆破投影的复合，且 $b=h\circ a$ 作为有理映射成立。

**证明。** 将 $T$ 嵌入射影空间，并在 $S$ 的函数域中以一组有理函数表示 $h$ 的射影坐标，其中一个取为 $1$。对每条素除子，取这组函数的最小阶的相反数作为系数，得到一个有限的有效 Cartier 除子 $D$。这些函数是 $\mathcal O_S(D)$ 的截面，并且没有公共除子，因为每条素除子处至少一个截面的阶恰为零。截面的正则性可在余维一处检查，因为 $S$ 正规。于是该线性系只可能有有限个基点。

在一个基点爆破，设截面的最小消失阶为 $m\ge1$。从总拉回共同除去 $m$ 重的例外因子，得到没有固定分量的新例外曲线性系。这是因为沿新例外曲线至少一个初项不恒为零，其他曲线则对应爆破前没有固定的曲线。在每一步，先选一个成员，再避开包含其任一不可约分量的有限组真线性子空间，可选到与它无共同分量的第二个成员。因此移动线丛的自交非负。每次换成新例外曲线丛，自交按定理 9.3 严格减少 $m^2$，故有限次后无基点。与[第三十章的平面线网](30_cremona_base_multiplicities_and_noether_inequality.md)一样，减少的是当前移动部分的平方，后续中心可以在前一次例外曲线上。

这些爆破给出 $a:W\to S$。无基点截面定义 $W$ 到射影空间的态射，其稠密开上的像已在闭子概形 $T$ 内。由 $W$ 约化，$T$ 的方程在整个 $W$ 上都为零，故得到 $b:W\to T$。$b$ 在共同稠密开给出 $h$，所以双有理，且因 $W$ 射影而适当。定理 9.8 把第二个态射也分解成点爆破投影。$\square$

## 习题

[查看本章题解](SOLUTIONS.md#第九章)

<div data-mb-exercise="ch09-ex01">

**练习 9.1。** 爆破 $\mathbb P^2$ 上两个不同的点。令 $L$ 为经过两个中心的直线，$L'$ 为其严格变换。计算 $(L')^2$、$K_{X_2}\cdot L'$、$K_{X_2}^2$，再用伴随公式核对 $L'$ 的典范度数。

</div>

<div data-mb-exercise="ch09-ex02">

**练习 9.2。** 第二次爆破的中心在 $E_1$ 上，第三次爆破的中心是第二次之后旧例外曲线的严格变换与 $E_2$ 的交点。用 $e_1,e_2,e_3$ 写出最终三条严格变换的类，给出它们的 $3\times3$ 交数矩阵，并把 $e_1+e_2+e_3$ 改用三条严格变换表示。

</div>

<div data-mb-exercise="ch09-ex03">

**练习 9.3。** 在 $\mathbb P^2$ 中取抛物线的射影闭包 $C=\{yw=x^2\}$ 和切线 $L=\{y=0\}$，齐次坐标为 $[x:y:w]$。先在 $p=[0:0:1]$ 爆破，再在 $C,L$ 严格变换的共同点爆破。用两次局部计算说明最后二者不交，并计算二者在最终曲面上的自交数。用交叉公式再核对一次。

</div>

<div data-mb-exercise="ch09-ex04">

**练习 9.4。** 在第七章的三点爆破上，令 $r_0=H-e_x-e_y-e_z$。用命题 7.5 证明 Cremona 对合在 Picard 群上的作用可以写成
$$
v\longmapsto v+(v\cdot r_0)r_0 .
$$
验证这个作用保持交数、平方为恒等，并固定典范类。

</div>

<div data-mb-exercise="ch09-ex05">

**练习 9.5。** 爆破平面三个不同的点，考察 $D=H-e_1-e_2-e_3$。求 $D^2$ 和 $K_{X_3}\cdot D$。证明：当且仅当三点共线时，这一类可由有效除子表示，并给出共线情形中的有效代表。提示：先看有效代表的推前次数，再看各例外类的系数。

</div>

<div data-mb-exercise="ch09-ex06">

**练习 9.6。** 设 $g:S\to T$ 是从光滑复射影曲面到正规复射影曲面的适当双有理态射，某个纤维的支撑恰是一条平方为 $-2$ 的光滑有理曲线 $C$。用相对典范除子的局部消失阶证明它的像点必奇异。

</div>

<div data-mb-exercise="ch09-ex07">

**练习 9.7。** 在 $\mathbb P^2$ 爆破两个不同的点。对回到原平面的投影说明两条例外曲线为何都可作为第一条收缩曲线。说明另一条在这一步后的自交为何没有变化，并说明能从 $K^2$ 读到什么。

</div>

<div data-mb-exercise="ch09-ex08">

**练习 9.8。** 取 $\mathbb P^2\dashrightarrow\mathbb P^1\times\mathbb P^1$ 的有理映射 $[x:y:z]\mapsto([x:z],[y:z])$。找出两个基点，并用局部爆破图说明只需各爆破一次。证明所得第二个投影恰收缩 $z=0$ 的严格变换，核对其平方以及两侧 $K^2$ 的差。

</div>
