# 第七章　热带折线上的点怎样提升回代数曲线

在 $1+X+Y=0$ 中，把 $X,Y$ 取成带有不同幂次的级数。最小幂如果只出现一次，它的系数就不会在求和时消掉；至少两项达到同一最小幂，方程才有可能成立。把幂次取负号，就得到本书一直画的最大值折线。但是，达到同一幂次只是一张入场券：还要使首项系数互相抵消，并且能够把后面的幂逐个补上。

先从代数曲线得到热带折线，再用首项的非奇异性逐项确定级数。对两条二项式边的横交，这套递推还能数出全部提升。随后改用一元分解，证明对任意 Laurent 超曲面，初始式在代数环面上的每个零点都能提升，包括奇异零点。最后从值群中的实际赋值过渡到实数折角，并说明联立方程需要怎样的初始理想。

## 7.1 最小幂为什么画成最大值

以 $t$ 为形式变量。用
$$
K=\bigcup_{N\ge1}\mathbb C((t^{1/N}))
$$
表示形式 Puiseux 级数域。每个成员的指数有一个公共分母 $N$，并有下界；两个成员可取分母的公倍数后在同一个 Laurent 级数域内运算。对 $c\ne0$，记 $\nu(c)$ 为最小指数、$\operatorname{lc}(c)$ 为相应非零系数，另记 $\nu(0)=+\infty$。乘积的首项来自两个首项相乘，所以 $\nu(cd)=\nu(c)+\nu(d)$。和的最小指数不小于两个指数的较小值；若二者不同，较小的一项无法被另一项抵消，必取等号。

取非零二变量 Laurent 多项式
$$
f(X,Y)=\sum_{a\in A} f_a X^{a_1}Y^{a_2},\qquad
A\subset\mathbb Z^2\text{ 有限},\quad f_a\in K^\times.
$$
代数坐标取 $X,Y\in K^\times$，故负整数幂也有定义。令 $z=(-\nu(X),-\nu(Y))$ 是实图上的坐标（实际取值在 $\mathbb Q^2$）。相应的最大值函数及其活动指数为
$$
F_f(z)=\max_{a\in A}\{\langle a,z\rangle-\nu(f_a)\},\qquad
A_z=\{a:\langle a,z\rangle-\nu(f_a)=F_f(z)\}.
$$
定义首项式
$$
\operatorname{in}_z f(U,V)=\sum_{a\in A_z}\operatorname{lc}(f_a)U^{a_1}V^{a_2}.
$$
这里 $z$ 记录**幂次**，而 $U,V$ 是用来表示**首项复系数**的新变量。

**命题 7.1（赋值的必要条件）。** 若 $f(X,Y)=0$，则 $z=(-\nu(X),-\nu(Y))\in\mathcal K(F_f)$，并且
$$
\operatorname{in}_z f\bigl(\operatorname{lc}(X),\operatorname{lc}(Y)\bigr)=0.
$$

**证明。** 每项 $f_aX^{a_1}Y^{a_2}$ 的最小指数是 $\nu(f_a)-\langle a,z\rangle$，即相应热带项的负数。最小指数恰由 $A_z$ 中的项取得，其和的该次数系数正是所写首项式的取值。若原和为零，这个系数必为零；若只有一个活动项，系数反而是三个非零系数的乘积，不能消掉。所以至少有两个不同活动指数，即 $z$ 落在折线上。

## 7.2 首项能解，还要把下一项接上

对有理点 $z$，固定一个公分母 $N$，同时涵盖各系数的级数指数和 $z$ 的两坐标。设 $\tau=t^{1/N}$、$b_z=\min_a(\nu(f_a)-\langle a,z\rangle)$。换元并除去公共幂
$$
\Phi_f(U,V;\tau)=t^{-b_z} f(t^{-z_1}U,t^{-z_2}V). \tag{7.1}
$$
所有系数都在 $\mathbb C[[\tau]]$ 中，置 $\tau=0$ 得 $\operatorname{in}_z f$。若要找指定赋值，只需在 $U,V$ 均为首项非零的级数中求 $\Phi_f=0$。

**引理 7.2（形式隐函数的一步递推）。** 设 $k\ge1$，$\boldsymbol\Phi=(\Phi_1,\ldots,\Phi_k)$ 的各行是系数在 $\mathbb C[[\tau]]$ 中的 $k$ 变量 Laurent 多项式。若 $\boldsymbol u_0\in(\mathbb C^\times)^k$ 满足 $\boldsymbol\Phi(\boldsymbol u_0;0)=0$，且关于变量的常项 Jacobian $J_0=D_{\boldsymbol U}\boldsymbol\Phi(\boldsymbol u_0;0)$ 可逆，则存在唯一
$\boldsymbol U\in(\mathbb C[[\tau]]^\times)^k$ 满足 $\boldsymbol U(0)=\boldsymbol u_0$ 及 $\boldsymbol\Phi(\boldsymbol U;\tau)=0$。

**证明。** 已知 $\boldsymbol U_j=\boldsymbol u_0+\cdots+\boldsymbol u_j\tau^j$，使残差模 $\tau^{j+1}$ 为零。把它改为 $\boldsymbol U_j+\boldsymbol v\tau^{j+1}$，则模 $\tau^{j+2}$，残差的变化仅为 $J_0\boldsymbol v\tau^{j+1}$。这是逐单项式展开的一阶公式：负幂也可展开，因为各变量的常项不为零，且 $2(j+1)\ge j+2$ 使二次变化消失在本步模数下。令 $\boldsymbol v$ 解一个系数矩阵为 $J_0$ 的线性方程，便唯一消去第 $j+1$ 阶残差。初始的 $\boldsymbol U_0$ 满足模 $\tau$ 方程；逐阶递推得到唯一形式级数，每阶等式都成立，因此原方程为零。此处只用形式级数，不需要解析收敛。

**推论 7.3（非奇异首项可提升）。** 若 $z\in\mathbb Q^2$，且 $\operatorname{in}_z f$ 在 $(\mathbb C^\times)^2$ 中有零点 $(u_0,v_0)$，在该点至少一个偏导非零，则存在 $f(X,Y)=0$，使 $(-\nu(X),-\nu(Y))=z$ 且首项系数为 $(u_0,v_0)$。

**证明。** 若对 $V$ 的偏导非零，在式（7.1）中把 $U$ 固定为常数 $u_0$，用引理 7.2 求 $V(0)=v_0$ 的形式解。若对 $U$ 的偏导非零则交换角色。再乘回所需的 $t$ 幂便得到 $X,Y$，且常项非零保证其赋值没有继续提高。

例如若一条边的活动项恰有两项，则首项式是非零单项式乘 $c+dU^{r_1}V^{r_2}$，其中 $r=(r_1,r_2)\ne0$、$cd\ne0$。令一个有非零指数的变量承担幂方程，另一个变量取 $1$，可在 $\mathbb C^\times$ 中选到一个根；对承担幂的变量求导，在这个根处非零。因而每个这样的有理边点都有提升。若首项式只有奇异零点，则上面的递推不适用，而不是断言不能提升。譬如 $(X-1)^2+t$ 的赋值零处首项式为 $(U-1)^2$，但在 Puiseux 域中确有 $X=1\pm i\,t^{1/2}$。

**例题 7.4（一个点怎样回到直线）。** 取 $f=1+X+Y$，若 $z=(r,r)$ 且 $r>0$ 为有理数，两项 $X,Y$ 活动。选 $X=t^{-r}$，再令 $Y=-t^{-r}-1$，两者的最小幂均是 $-r$，首项系数分别为 $1,-1$。若 $z=(r,0)$、$r<0$，沿用同一公式，此时 $X$ 的最小幂为 $-r>0$，而 $Y$ 的最小幂为 $0$，得到另一条射线上的点。这解释了为什么不能把普通复数绝对值与此处的首项赋值混用。

## 7.3 两条横交的二项式边恰有一个行列式那么多提升

**定理 7.5（二项式首项的横交提升数）。** 设 $f,g\in K[X^{\pm1},Y^{\pm1}]$，点 $z$ 是其两条热带曲线横交的交点，且各自恰有两个活动项。分别记两方活动指数之差为 $r,s\in\mathbb Z^2$。则在 $K^\times\times K^\times$ 中，使 $f=g=0$ 且赋值坐标恰为 $z$ 的不同解共有 $|\det(r,s)|$ 个，等于第五章给定的横交重数。

**证明。** 两条热带边的法向分别是 $r,s$；横交说明它们不平行。两边的端点等式具有整数系数、有理常数，解得 $z$ 有理。除去各首项式的非零首项单项式，首项方程变成
$$
U^{r_1}V^{r_2}=c,\qquad U^{s_1}V^{s_2}=d
$$
其中 $c,d$ 是非零复数。记 $h=\gcd(|r_1|,|r_2|)$，取本原向量 $p=r/h$ 与整数 $a,b$ 满足 $p_1a+p_2b=1$。换单项式坐标
$$
W=U^{p_1}V^{p_2},\qquad Z=U^{-b}V^a.
$$
指数矩阵行列式为 $1$，所以逆矩阵仍为整数矩阵，这是复数非零坐标上的双射。将 $s$ 在两行组成的基里写成 $s=k p+\ell(-b,a)$，有 $\det(r,s)=h\ell$。于是新方程为 $W^h=c$ 与 $W^kZ^\ell=d$。第一个有 $h$ 个非零根；对每个根，第二个有 $|\ell|$ 个非零根（若 $\ell<0$，先取倒数再求幂）。总共有 $|\det(r,s)|$ 组首项系数。

用 $U\partial_U,V\partial_V$ 对两条幂方程求导。在任一首项解上，两行分别为 $c\,r$、$d\,s$，矩阵可逆。改回普通偏导只再乘非零坐标的倒数；将先前除掉的单项式乘回来，也只给每行乘一个非零数，因为方程本身在根处为零。因此两条正规化后的式（7.1）满足引理 7.2，可在共同的 $\mathbb C[[t^{1/N}]]$ 中对每组首项唯一提升。若另有一个分母更大的 Puiseux 解，可把两者放进共同的更大分母级数域；在那里同一引理仍保证在给定首项下唯一，所以没有漏数。

最后，两活动线段的 Minkowski 和是以 $r,s$ 为边的平行四边形，面积为 $|\det(r,s)|$，和第五章重数一致。这里用到了各首项式确实只有两项、两边横交；仅凭两条任意热带曲线的稳定交叉，不可断言固定系数的原代数方程已有这么多交点。

## 7.4 任意 Laurent 超曲面的提升

如果首项是一个重根，逐项消去残差时就可能遇到零导数。改在代数闭域内分解一元方程，可以读出哪些根有指定余数，也能看出重数怎样被保留。再把多元初始式限制到一条经过指定余点的曲线上，就能把这个办法用在任意多个变量的单个方程上。

设 $L$ 是代数闭域，带有实值加法赋值 $v\colon L^\times\to\mathbb R$，即 $v(ab)=v(a)+v(b)$，$v(a+b)\ge\min\{v(a),v(b)\}$，并约定 $v(0)=+\infty$。记
$$
\Gamma=v(L^\times),\qquad
\mathcal O=\{a\in L:v(a)\ge0\},\qquad
\mathfrak m=\{a\in L:v(a)>0\},\qquad
k=\mathcal O/\mathfrak m.
$$
把 $\mathcal O$ 中的元素取余记为 $\overline a$。单位就是赋值为零的元素，恰好有非零余数。这里直接使用赋值坐标 $w$ 和**最小值**。本书前面图上的最大值坐标是 $z=-w$。

给定 $n\ge1$ 和非零 Laurent 多项式 $f=\sum_{\alpha\in A}c_\alpha X^\alpha$，其中 $A\subset\mathbb Z^n$ 有限、$c_\alpha\in L^\times$。对实权 $w\in\mathbb R^n$，令
$$
m_f(w)=\min_{\alpha\in A}\bigl(v(c_\alpha)+\langle\alpha,w\rangle\bigr),
\qquad
\mathcal B(f)=\{w:\text{至少两个不同的 }\alpha\text{ 取得 }m_f(w)\}.
$$
若 $w\in\Gamma^n$，选取 $b_i\in L^\times$ 使 $v(b_i)=w_i$，再取 $d\in L^\times$ 使 $v(d)=m_f(w)$。正规化并逐系数取余得到
$$
P_w(U)=d^{-1}f(b_1U_1,\ldots,b_nU_n)
\in\mathcal O[U_1^{\pm1},\ldots,U_n^{\pm1}],
\qquad
\operatorname{in}_w f=\overline{P_w}.
$$
等号达到最小值的项恰有单位系数，所以 $\operatorname{in}_w f\ne0$，其指数正是取得最小值的指数。若改用 $b_i'=b_ie_i$、$d'=du$，则 $e_i,u\in\mathcal O^\times$，初始式随之变成 $\overline u^{-1}\overline{P_w}(\overline e_1U_1,\ldots,\overline e_nU_n)$。因此初始式的坐标依赖选择，而它在 $(k^\times)^n$ 中有没有零点与选择无关。对 §7.2 的 Puiseux 域，取 $b_i=t^{w_i}$、$d=t^{m_f(w)}$ 就回到式（7.1）。

**引理 7.6（一元分解与取余）。** 剩余域 $k$ 代数闭。若 $P(T)\in\mathcal O[T]$ 的约化 $\overline P(T)$ 非零，则对任意 $\xi\in k^\times$，$\xi$ 在 $\overline P$ 中的重数等于 $P$ 的那些取余为 $\xi$ 的赋值零根的重数之和。

**证明。** 先把 $k[T]$ 中的任意首一多项式逐系数提升为 $\mathcal O[T]$ 中的首一多项式。它在 $L$ 中分解。若有根 $r$ 赋值为负，最高次项在 $r$ 的取值赋值将严格小于所有低次项，不能抵消。因此所有根都在 $\mathcal O$ 中。分解逐项取余就得到原来首一多项式在 $k$ 中的分解。

对一般的 $P$，写成 $P=a\prod_j(T-r_j)$，根按重数重复列出。对 $v(r_j)<0$ 的因子提出 $-r_j$，写成 $(-r_j)(1-T/r_j)$，将所有提出的常数并入 $a$，得标量 $a'$。余下的各个因子都在 $\mathcal O[T]$ 内，取余分别为
$$
\begin{array}{c|ccc}
v(r_j) & <0 & >0\ \text{（含 }r_j=0\text{）} & =0\\ \hline
\text{因子的约化} & 1 & T & T-\overline r_j .
\end{array}
$$
各约化相乘非零，所以因子积的系数最小赋值为零。$P$ 的系数最小赋值也是零，故 $v(a')=0$。乘回 $\overline{a'}$ 不改变根的重数，非零余根只能来自表中最右一列。这就得到所述等式。

**定理 7.7（超曲面提升）。** 对 $w\in\Gamma^n$，$f=0$ 在 $(L^\times)^n$ 中有满足 $v(x_i)=w_i$ 的解，当且仅当 $w\in\mathcal B(f)$。更精确地，对上述选定的 $b_i,d$，任意满足 $\operatorname{in}_w f(\eta)=0$ 的 $\eta\in(k^\times)^n$ 都可实现为解的正规化余数 $\overline{x_i/b_i}=\eta_i$。

**证明。** 先检验必要性。若 $f(x)=0$ 且各坐标具有指定赋值，$x_i/b_i$ 都是单位。代入 $P_w$ 并取余即得 $\operatorname{in}_w f(\overline{x/b})=0$。单项式在非零坐标上不可能为零，所以必须至少有两个活动指数。

反过来，若有两个不同活动指数，就能选一个坐标，使它们在该坐标上的幂次不同。把 $\operatorname{in}_w f$ 看作关于这一坐标的 Laurent 多项式，已有至少两个非零系数。这些系数是其余坐标的 Laurent 多项式。取这些非零系数的乘积，清除负幂后得到一个非零普通多项式。由于代数闭域 $k$ 无限，这个多项式能在某组全非零坐标上取非零值。具体地，对变量个数归纳，先选值使关于最后一个变量的至少一个系数非零，再避开最后一个变量的有限个根和零。这样特化其余坐标后，一元初始式仍至少有两项。除去最小幂，所得一元多项式有非零常项且次数为正，所以在 $k$ 中有非零根。这给出了一个初始余点。

现在给定任意初始余点 $\eta$，取单位 $u_i\in\mathcal O^\times$ 满足 $\overline{u_i}=\eta_i$。选取 $q\in\mathbb Z^n$，使各活动指数对应的 $\langle q,\alpha\rangle$ 两两不同。例如取 $q=(1,N,\ldots,N^{n-1})$，避开由各指数差给出的有限个非零整系数多项式的整数根。顺着经过 $\eta$ 的单项式曲线特化
$$
U_i=u_iT^{q_i},\qquad
Q(T)=T^M P_w(u_1T^{q_1},\ldots,u_nT^{q_n})\in\mathcal O[T],
$$
其中整数 $M\ge0$ 选得足够大以清除所有负幂。约化后，活动项的幂次两两不同，所以 $\overline Q\ne0$。在 $T=1$ 处，$\overline Q(1)=\operatorname{in}_w f(\eta)=0$。引理 7.6 给出 $v(s)=0$、$\overline s=1$ 的根 $s$。于是
$$
x_i=b_i u_i s^{q_i}
$$
满足 $f(x)=0$、$v(x_i)=w_i$ 和 $\overline{x_i/b_i}=\eta_i$。引理 7.6 允许 $1$ 是重根，因此这里无须任何导数可逆条件。

**例题 7.8（同时移动两个坐标）。** 在 Puiseux 域中取 $f=(X-1)(Y-1)+t$ 和 $w=(0,0)$。初始式 $(U-1)(V-1)$ 在 $(1,1)$ 处两个偏导都为零。把任一坐标固定为常数 $1$，方程始终等于 $t$。沿 $X=Y=S$ 则得到 $(S-1)^2+t=0$，两个根 $S=1\pm i\,t^{1/2}$ 都有余数 $1$。因此指定余点可以提升，而这样的提升可能有多个。Puiseux 域 $K$ 的代数闭性是牛顿–Puiseux 定理，可作为定理 7.7 应用于 $K$ 的外部输入。[Sambale，《An Invitation to Formal Power Series》，定理 7.10](https://link.springer.com/article/10.1365/s13291-022-00256-6)

## 7.5 从实际赋值到实数权重

**推论 7.9（超曲面的实折角）。** 承接定理 7.7，进一步假定 $v$ 非平凡。记 $V(f)=\{x\in(L^\times)^n:f(x)=0\}$，并逐坐标取赋值。则
$$
\overline{\{(v(x_1),\ldots,v(x_n)):x\in V(f)\}}^{\,\mathbb R^n}
=\mathcal B(f).
$$

**证明。** 折角集是关于活动项并列最小的有限个闭多面体的并，因而闭。代数闭性使 $\Gamma$ 对除以正整数封闭，因为任意 $a\in L^\times$ 都有相应次方根。非平凡性给出一个非零 $\gamma\in\Gamma$，$\mathbb Q\gamma\subseteq\Gamma$ 在 $\mathbb R$ 中稠密。

给定 $w\in\mathcal B(f)$，固定它的活动指数集 $A_w$，并从中取一项 $\alpha_0$。使 $A_w$ 中各项与 $\alpha_0$ 并列的方程是
$$
\langle\alpha-\alpha_0,y\rangle
=v(c_{\alpha_0})-v(c_\alpha)\qquad(\alpha\in A_w).
$$
其余指数对应严格不等式。上述方程有实解 $w$，以有理数作行消元，可取一个各坐标都在 $\Gamma$ 中的特解，并得到齐次解空间的有理基。把表示 $w$ 的实自由参数用 $\Gamma$ 中的参数逼近，就得到方程组的 $\Gamma^n$ 值解趋近 $w$。有限多个严格不等式在充分靠近 $w$ 时仍成立，所以这些权仍在折角集上。定理 7.7 把每个这样的权实现为一个点的赋值。由必要性和闭性，也得到反向包含。

例如在 $K$ 上，值群为 $\mathbb Q$，实折角上的无理权可以由实际赋值逼近。非平凡性在此处有用。若赋值平凡，所有实际赋值向量都为零，$1+X+Y$ 的实折角仍包含整条射线 $\{(a,0):a\ge0\}$。

### 联立方程的初始理想

设 $I\subseteq L[X_1^{\pm1},\ldots,X_n^{\pm1}]$ 是理想，$V(I)$ 是所有 $f\in I$ 在 $(L^\times)^n$ 中的公共零点集。对 $w\in\Gamma^n$，沿用同一组 $b_i$，对每个非零 $f\in I$ 分别选 $d$ 并取初始式。这些初始式在 $k[U_1^{\pm1},\ldots,U_n^{\pm1}]$ 中生成的理想叫**初始理想** $\operatorname{in}_w(I)$。也可以先换元 $X_i=b_iU_i$，再用换元后理想中系数都在 $\mathcal O$ 内的方程取余。系数最小赋值为正的方程取余为零，最小赋值为零的方程给出初始式，因此得到同一个约化理想。

在非平凡赋值下，热带几何基本定理给出
$$
\overline{\{(v(x_1),\ldots,v(x_n)):x\in V(I)\}}^{\,\mathbb R^n}
=\bigcap_{0\ne f\in I}\mathcal B(f).
$$
对 $w\in\Gamma^n$，右侧包含 $w$ 等价于 $\operatorname{in}_w(I)$ 是真理想。实闭包与折角交集的等式，以及初始理想判据，来自 [Maclagan–Sturmfels，《Introduction to Tropical Geometry》，定理 3.2.3](https://doi.org/10.1090/gsm/161)。

若 $\eta\in(k^\times)^n$ 是初始理想的零点，它还可同时提升为 $V(I)$ 中满足 $v(x_i)=w_i$、$\overline{x_i/b_i}=\eta_i$ 的点。这个给定余点的同时提升使用 [Osserman–Payne，《Lifting Tropical Intersections》，定理 4.2.5 与注 4.2.6](https://sites.lsa.umich.edu/sdpayne/wp-content/uploads/sites/1450/2025/08/Lifting-tropical-intersections-compressed.pdf#page=26)。

[第十三章](13_constant_linear_tropical_lifting_and_initial_spaces.md)从常系数线性空间出发实际构造提升，[第十五章](15_tropical_linear_initial_matroids_and_valued_lifting.md)用初始拟阵处理带赋值系数的线性方程。

折角交集要用理想中的所有非零方程。练习 7.5 中 $f$ 与 $g_1$ 的折角相同，但理想还含有 $g_1-f=tY$。这个单项式在 Laurent 环中可逆，折角为空，而且两方程在非零坐标上无法同时为零。

## 习题

[查看本章题解](SOLUTIONS.md#第七章)

<div data-mb-exercise="ch07-ex01">

**练习 7.1。** 取 $f=1+t^2X+t^{-1}Y$。求热带直线的顶点，分别给出三条射线上任一有理点和顶点的显式提升。可以把 $t^2X,t^{-1}Y$ 先当作新变量。

</div>

<div data-mb-exercise="ch07-ex02">

**练习 7.2。** 对 $f=1+3XY+2X^2Y^2+tX$，取 $z=(1/2,-1/2)$。计算首项式并证明当 $U=1$ 时有两个可提升的非零首项。写出两个正规化解 $V(\tau)$ 的常项和 $\tau=t^{1/2}$ 的一次项。

</div>

<div data-mb-exercise="ch07-ex03">

**练习 7.3。** 证明 $(X-1)^2+t=0$ 无法在 $\mathbb C((t))$ 中求解，却能在 $\mathbb C((t^{1/2}))$ 中求解。比较这两个根的赋值、首项系数，说明哪一步不是引理 7.2 的简单根递推。

</div>

<div data-mb-exercise="ch07-ex04">

**练习 7.4。** 在 $(x,y)=(0,0)$ 处，对
$$
f=X^2Y-1+tX,\qquad g=XY^3-1+t^2Y
$$
求出横交重数和所有可能的首项系数。对任一首项 $(\zeta,\zeta^{-2})$，写出提升中 $X/\zeta$ 和 $Y/\zeta^{-2}$ 的 $t$ 一次项。

</div>

<div data-mb-exercise="ch07-ex05">

**练习 7.5。** 取 $f=1+X+Y$、$g_1=1+X+(1+t)Y$、$g_2=1+(1+t)X+(1+2t)Y$。比较 $f$ 和这两个 $g_i$ 的热带曲线及稳定交叉，再分别求两套原方程在 $(K^\times)^2$ 中的全部公共解。这里为什么不能用定理 7.5 直接数代数解？

</div>

<div data-mb-exercise="ch07-ex06">

**练习 7.6。** 在 Puiseux 域中取 $P(T)=t(T-1)^2(T-t)(T-t^{-1})$。先按引理 7.6 整理因子，说明 $P\in\mathcal O[T]$ 并计算 $\overline P$。分别指出三个不同根的赋值，并解释余根 $1$ 的重数来自哪个因子。

</div>

<div data-mb-exercise="ch07-ex07">

**练习 7.7。** 对 $f=(X-Y)^2+t$，在权 $w=(0,0)$ 处指定余点 $(1,1)$。先说明沿 $X=Y$ 无法解方程，再沿 $X=S,\ Y=S^2$ 算出一元约化。求出这条曲线上余数为 $1$ 的所有 $S$，并列出它们在 $t^{1/2}$ 次的系数。

</div>

<div data-mb-exercise="ch07-ex08">

**练习 7.8。** 取 $f=X+Y-1$，在最小值坐标中考察 $w=(\sqrt2,0)$。说明它在实折角上，且没有恰好取此赋值的 Puiseux 点。构造一列 $f=0$ 的 Puiseux 点，使它们的赋值向量趋于 $w$，再写出对应的最大值坐标极限。

</div>
