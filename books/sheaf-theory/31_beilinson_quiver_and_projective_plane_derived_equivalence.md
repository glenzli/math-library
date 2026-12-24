# 第三十一章　射影平面的三组顶点和不能漏掉的二步关系

射影直线的两个生成对象之间有两条箭头，但没有长度为二的路径。射影平面多出一个生成对象，两条路径可以相继走，先乘这个坐标还是先乘另一个坐标却应得到同一张映射。忽视这些交换关系，会把真正只有六维的二次截面空间算成九维，也会漏掉模的二阶扩张。本章先写下每个有限模都可用的两步投射分解，再用上一章的三个线丛验证导出等价。两端的计算会使用同一套箭头方向。

## 31.1　从三条标记线丛到带关系的箭头

在 $X=\mathbf P(V)$ 上令 $E_i=\mathcal O(i)$（$0\le i\le2$）、$T=E_0\oplus E_1\oplus E_2$、$A=\operatorname{End}_X(T)$，乘法为复合。记 $W=V^\vee=H^0(X,\mathcal O(1))$，$e_i$ 是 $E_i$ 对应的投影幂等元。对 $w\in W$，设 $a_w:E_0\to E_1$、$b_w:E_1\to E_2$ 都表示乘截面 $w$。因此
$$
b_w a_v=b_v a_w\qquad (w,v\in W) .
\tag{31.1}
$$
取 $W$ 的基，得到两段各三条的长度一箭头。九条长度二基路径经过三条独立的交换关系降到六条，其像正好给 $\operatorname{Sym}^2 W$ 的单项式基。[上一章](30_projective_plane_diagonal_and_beilinson_filtration.md)的 (30.5) 表明其它同态空间只有三个对角的 $k$，没有反向同态。故路径表示没有其它关系，$A$ 维数为 $3+6+6=15$。

若用右模 $M$，令 $M_i=M e_i$。因为 $a_w\in e_1 A e_0$、$b_w\in e_2 A e_1$，右乘定义的表示方向分别为
$$
C_w:M_1\to M_0,\qquad B_w:M_2\to M_1,\qquad
C_v B_w=C_w B_v .
\tag{31.2}
$$
反过来，从三个有限维空间、两族随 $w$ 线性变化的映射，以及 (31.2)，可以唯一作出一个右模：用三个投影规定幂等元的作用，用箭头规定一次作用，二次作用由乘法及关系决定。相应的 $A$ 称为射影平面的 Beilinson 箭图代数。

## 31.2　为任意有限右模写下投射分解

设 $P_i=e_i A$，它是右正则模的投射直和项；将其在幂等元 $e_j$ 处取分量，即得同态空间 $\operatorname{Hom}_X(E_j,E_i)$。下文各张量未标底环时均在 $k$ 上。定义
$$
\begin{aligned}
Q_0&=(M_0\otimes P_0)\oplus(M_1\otimes P_1)\oplus(M_2\otimes P_2),\\
Q_1&=(M_1\otimes W\otimes P_0)\oplus(M_2\otimes W\otimes P_1),\\
Q_2&=M_2\otimes\bigwedge^2 W\otimes P_0 .
\end{aligned}
\tag{31.3}
$$
增广 $\varepsilon:Q_0\to M$ 将 $m\otimes p_i$ 送到 $mp_i$。定义 $d_1:Q_1\to Q_0$ 的两项为
$$
\begin{aligned}
m_1\otimes w\otimes p_0 &\ \longmapsto\
    m_1\otimes a_w p_0-C_w(m_1)\otimes p_0,\\
m_2\otimes w\otimes p_1 &\ \longmapsto\
    m_2\otimes b_w p_1-B_w(m_2)\otimes p_1 .
\end{aligned}
\tag{31.4}
$$
从交换关系得到 $d_2:Q_2\to Q_1$：
$$
\begin{aligned}
m\otimes(w\wedge v)\otimes p_0\ \longmapsto\
  &(B_wm\otimes v-B_vm\otimes w)\otimes p_0\\
  &\quad +m\otimes w\otimes a_v p_0-m\otimes v\otimes a_w p_0 .
\end{aligned}
\tag{31.5}
$$
右边对 $w,v$ 交替，故定义在外幂上，特征二也成立。各公式都与右乘交换。由箭头作用的定义有 $\varepsilon d_1=0$；对 (31.5) 施 (31.4)，$M_1$ 项直接抵消、$M_2$ 项由 (31.1) 抵消、$M_0$ 项由 (31.2) 抵消，所以 $d_1d_2=0$。

**定理 31.1（长度二的正合分解）。** 上述映射给出 $0\to Q_2\to Q_1\to Q_0\to M\to0$ 的正合列。

**证明。** 逐顶点检查即可，因为取分量 $N\mapsto N e_j$ 是向一个直和分量投影，保持正合，并且三分量湮灭意味着模为零。顶点 $2$ 的增广是恒等，其它项为零；在顶点 $1$，$Q_0 e_1=M_1\oplus(M_2\otimes W)$，映射的核恰由 $m\otimes w\mapsto(-B_wm,m\otimes w)$ 给出，和 (31.4) 一致。

顶点 $0$ 的 $Q_0$ 分量依次是 $M_0$、$M_1\otimes W$、$M_2\otimes\operatorname{Sym}^2 W$。$d_1$ 从第二类 $Q_1$ 项到最后分量是对称乘法 $M_2\otimes W\otimes W\to M_2\otimes\operatorname{Sym}^2 W$，是满射。故对增广核中的任一元，可先减掉一个 $d_1$ 像，使最后分量为零；再用第一类 $Q_1$ 项消去中间分量。第一分量在增广下是恒等，所余也为零，从而 $\ker\varepsilon=\operatorname{im}d_1$。

再取 $d_1$ 的核。它在 $M_2\otimes W\otimes W$ 中的投影落在对称乘法的核，即 $M_2\otimes\bigwedge^2 W$ 的像。这个像的嵌入把 $w\wedge v$ 送到 $w\otimes v-v\otimes w$：以一组选定基检查，各对不同基向量的这类差恰好组成核的基。式 (31.5) 投影到这里就是此嵌入，所以 $d_2$ 单射。减去对应的 $d_2$ 像之后，只剩第一类 $Q_1$ 项；它经 $d_1$ 在 $M_1\otimes W$ 分量上是恒等，故它只能为零。$\square$

## 31.3　伴随在哪些对象上需要真的检验

**定理 31.2（射影平面的 Beilinson 导出等价）。** 记 $\operatorname{mod}_{\rm fd}A$ 为有限维右模范畴。以下函子互为逆等价：
$$
D^b(\operatorname{mod}_{\rm fd}A)\ \mathop{\rightleftarrows}\limits^{L}_{R}\
D^b_{\rm coh}(X),\qquad
L(M)=M\otimes_A^{\mathbf L}T,\quad
R(F)=R\operatorname{Hom}_X(T,F).
\tag{31.6}
$$
这里 $T$ 是左 $A$ 模；在 $R(F)$ 上的右作用是预复合。

**证明。** 定理 31.1 让每个有限维模由有限投射模的有界复形表示，截断三角再把这一结论推广到有界对象。用这些复形计算左边的导出张量，结果有界且相干。对右边，$T$ 局部自由，故可用 $R\Gamma(X,T^\vee\otimes F)$ 计算其底层向量空间复形。相干层上同调有限维并在次数二以上消失（可用三张仿射标准图算），所以输出有界且有限维。若先在所有右模的导出范畴表示此输出，有限投射分解保证有限模的有界导出范畴全忠实嵌入那里；任一有界、有限维的上同调对象由有限次截断从有限模得到，因此该输出确在所写的范畴内。

取投射分解和层的内射分解，通常的张量–Hom 伴随逐项成立且与微分相容，所以 (31.6) 是一对导出伴随。$L(P_i)=E_i$，而 (30.5) 说明 $H^q(X,E_j^\vee\otimes E_i)=0$ 对 $q>0$ 成立，因为扭转次数 $i-j$ 只在 $-2$ 到 $2$ 之间。于是 $R(E_i)=\operatorname{Hom}_X(T,E_i)=e_i A$，只在零度。伴随单位在 $P_i$ 处确实是把 $e_i$ 送到 $T\to E_i$ 的投影，故为同构；余单位在 $E_i$ 处是 $e_i A\otimes_A T\to E_i$ 的评价，也为同构。两边使单位或余单位为同构的对象各自对移位、有限直和和取锥封闭。前者由定理 31.1 的 $P_i$ 生成，后者由推论 30.3 的 $E_i$ 生成，故两边处处为同构。$\square$

**例 31.3。** 给定 $p\in X(k)$，点层的像 $R(k(p))$ 集中在零度，在三个顶点均为一维。选一个非零代表向量 $s\in V$ 作为 $p$ 的标架，两族箭头都由同一个线性泛函 $w\mapsto w(s)$ 给出：它们就是相邻两个线丛纤维之间的截面乘法在预复合后的作用。反之，两个非零箭头族若各出现在维数向量 $(1,1,1)$ 的表示中，(31.2) 迫使这两个泛函成比例，经改变顶点的基可化为相同泛函。这样恰好读回一个射影点。允许其中一族为零时，同一维数向量也可描述不来自点层的模。

相比之下，$R(\mathcal O(-1))$ 的 $i$ 分量来自 $H^\bullet(X,\mathcal O(-1-i))$；只有 $i=2$、次数 $2$ 给一维，于是它对应于顶点 $2$ 的简单模移到上同调次数 $2$。这说明等价不是把相干层直接换成普通模的阿贝尔范畴等价。本章的射影平面情形可与 [Beilinson 的一般构造](https://geodesic.mathdoc.fr/item/FAA_1978_12_3_a9/) 对照；上面的具体投射分解和箭头方向已独立给出。

## 习题

[查看本章题解](SOLUTIONS.md#第三十一章)

<div data-mb-exercise="ch31-ex01">

**练习 31.1。** 固定 $W$ 的基 $x_0,x_1,x_2$，写出 $A$ 的路径基及所有独立的二次关系。计算 $P_0,P_1,P_2$ 的维数向量，并说明为什么在右模上箭头反向。

</div>

<div data-mb-exercise="ch31-ex02">

**练习 31.2。** 记 $S_i$ 为仅在顶点 $i$ 有一维空间的简单右模。用 (31.3) 写出 $S_1,S_2$ 的投射分解，沿 $L$ 计算其在射影平面上的像。请保留不能凭坐标选择省略的常数行列式线。

</div>

<div data-mb-exercise="ch31-ex03">

**练习 31.3。** 令 $M_p=R(k(p))$，其中 $p\in X(k)$。用 (31.3) 计算 $\operatorname{Ext}^j_A(M_p,M_q)$ 的维数，分别处理 $p=q$ 和 $p\ne q$。不援引射影平面上的 Ext 计算。

</div>

<div data-mb-exercise="ch31-ex04">

**练习 31.4。** 计算 $R(\mathcal O(3))$ 的维数向量与上同调次数。用三个 $P_i$ 的维数向量写出它的 Grothendieck 群类，再在层侧用没有公共零点的三个坐标的 Koszul 列核对答案。

</div>

<div data-mb-exercise="ch31-ex05">

**练习 31.5。** 求 $\operatorname{Ext}^2_A(S_2,S_0)$，据此证明有限维右模范畴的整体维数恰为二。再用两简单模在几何侧的像检查这个二阶扩张的维数，并写出对应的行列式配对。

</div>
