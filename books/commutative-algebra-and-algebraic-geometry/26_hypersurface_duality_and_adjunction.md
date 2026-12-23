# 第二十六章　用一个齐次方程把射影空间的迹传给超曲面

第二十五章用 Euler 示性数算出了平面曲线的算术亏格。这里改问一个更具体的问题：曲线扭转以后的一阶上同调，到底与哪一组齐次多项式对偶？答案来自超曲面定义序列的连接映射。把它与射影空间上一项 Laurent 系数的配对合起来，就能直接说明对偶、乘法以及典范扭数为何同时出现。

## 26.1　乘方程的对偶还是乘同一个方程

设 $P=\mathbf P^n_k$，$n\ge2$，$S=k[T_0,\ldots,T_n]$。用 $S_d=0$ 约定负次数。固定非零的 $a$ 次齐次式 $f$，$a\ge1$，令 $X=V(f)\subset P$，$R=S/(f)$，记 $w=a-n-1$。由于 $S$ 是整环，乘 $f$ 给分次单射，层化并扭转后得到
$$
0\longrightarrow\mathcal O_P(d-a)\xrightarrow{f}\mathcal O_P(d)
\longrightarrow i_*\mathcal O_X(d)\longrightarrow0,
\tag{26.1}
$$
其中 $i:X\hookrightarrow P$。按第二十四章，闭推前不改变这里计算的上同调。

第二十三章给了射影空间上的完美配对
$$
S_{-j-n-1}\times H^n(P,\mathcal O_P(j))
 \longrightarrow k
$$
及其迹 $\operatorname{Tr}_P$：乘后在次数 $-n-1$ 的 Laurent 表达中，取 $T_0^{-1}\cdots T_n^{-1}$ 的系数。由乘法结合，$H^n(P,\mathcal O_P(d-a))\xrightarrow{f}H^n(P,\mathcal O_P(d))$ 的对偶就是 $S_{-d-n-1}\xrightarrow{f}S_{w-d}$，没有另外一套方程。

**定理 26.1（超曲面的顶次对偶）。** 对任意整数 $d$，有 $H^0(X,\mathcal O_X(d))=R_d$，且 $H^j(X,\mathcal O_X(d))=0$ 对 $0<j<n-1$ 或 $j>n-1$ 成立。连接映射
$$
\partial_w:H^{n-1}(X,\mathcal O_X(w))\longrightarrow H^n(P,\mathcal O_P(-n-1))
$$
为同构，定义 $\operatorname{Tr}_X=\operatorname{Tr}_P\partial_w$。乘法再取迹给完美配对
$$
H^0(X,\mathcal O_X(w-d))\times H^{n-1}(X,\mathcal O_X(d))\longrightarrow k.
\tag{26.2}
$$
这些结论不要求 $X$ 光滑。

**证明。** 射影空间扭层的 $H^1$ 为零（因为 $n\ge2$），(26.1) 的截面序列给 $H^0(X,\mathcal O_X(d))=R_d$。两侧扭层在 $0<j<n$ 的群都消失，故 $X$ 的中间群消失，且顶次群由 $\partial_d$ 识别为
$$
\ker\!\left(H^n(P,\mathcal O_P(d-a))\xrightarrow{f}H^n(P,\mathcal O_P(d))\right).
$$
这个 $f$ 映射是满射，因为它的对偶正是已知单射的多项式乘法。因此 $H^n(X,\mathcal O_X(d))=0$；更高次也由长正合列消失。取 $d=w$ 时，目标 $H^n(P,\mathcal O_P(w))$ 为零，因为它的对偶是 $S_{-a}=0$；所以 $\partial_w$ 是同构。

有限维线性代数给出上面核的对偶：它就是 $S_{w-d}$ 商去 $fS_{-d-n-1}$，即 $R_{w-d}$。这已经证明两空间对偶，还要核对配对确实是 (26.2) 的乘法。将一个 $R_{w-d}$ 的元素提升为 $G\in S_{w-d}$，以 $G$ 同时乘 (26.1) 的三项，得到从扭数 $d$ 的序列到扭数 $w$ 序列的态射。连接映射自然性给
$$
\partial_w(G|_X\cdot \alpha)=G\,\partial_d(\alpha).
$$
所以乘积的 $\operatorname{Tr}_X$ 正是上述对偶的环境迹。改用另一提升时，差是 $f$ 的倍数，乘进给定核后读出为零。这就是配对良定义且完美的原因。$\square$

## 26.2　光滑时，扭数对应顶次微分

若 $X$ 的各仿射图上的定义方程满足 Jacobian 光滑条件，在局部记方程为 $F$。将关系微分，余法正合列在该图上把 $F$ 的类送到 $dF$。某个偏导数为单位时，$dF$ 在环境微分模中张成自由直和项，故前一箭头确是单射。由于 $f$ 的局部方程按 $\mathcal O_P(-a)$ 的框架变换，模掉 $f$ 后其微分以同样方式变换；于是得到
$$
0\to\mathcal O_X(-a)\xrightarrow{df} i^*\Omega^1_{P/k}\to\Omega^1_{X/k}\to0.
$$
这里第一箭头的记号指各图的局部方程微分，并不是把齐次式当作全局函数来微分。对该正合列取行列式，用第二十二章的 Euler 正合列给出的 $\det\Omega^1_{P/k}\cong\mathcal O_P(-n-1)$，得到伴随公式
$$
\omega_X:=\bigwedge^{n-1}\Omega^1_{X/k}\ \cong\ \mathcal O_X(a-n-1).
$$
局部可通过选取一组补基验证行列式公式：先取核的基，再抬起商的基，改变抬升只加上核中的向量，故最高外积不变。这说明这些局部同构能粘合。余法列的一般背景见 [Stacks Project, Tag 06BB](https://stacks.math.columbia.edu/tag/06BB)。

对光滑平面曲线，可把这一局部计算读成微分。取图的坐标 $x,y$ 和方程 $F(x,y)=0$；在 $F_y$ 可逆处用 $dx/F_y$，在 $F_x$ 可逆处用 $-dy/F_x$，它们在交集上由 $F_x\,dx+F_y\,dy=0$ 相等。这个局部生成元反映选取的环境坐标与局部方程；换图时按上面的行列式公式粘合。

## 26.3　从次数看到上同调的终点

在 $\mathbf P^2$ 取一个三次式，$w=0$，所以
$$
H^1(X,\mathcal O_X(d))^\vee=R_{-d}.
$$
例如 $d=0$ 时右边是一维，$d=1$ 后全部为零；$d=-1$ 时右边是三个线性坐标的张成空间。若三次曲线光滑，典范线丛平凡。若三次式有分支或重因子，配对公式仍然成立，但这里不能由此宣称 $\Omega^1_{X/k}$ 是线丛。这区分了从方程序列得到的对偶，与用光滑微分识别其扭数的额外步骤。下一章将同一过程连做多次。

## 习题

[查看本章题解](SOLUTIONS.md#第二十六章)

<div data-mb-exercise="ch26-ex01">

**练习 26.1。** 任取一条五次平面曲线（不要求光滑），求扭数 $d=0,1,2,3$ 的零阶和一阶上同调维数。用第二十五章的多项式核对 Euler 示性数，并找出从哪一个非负扭数起，一阶群永久消失。

</div>

<div data-mb-exercise="ch26-ex02">

**练习 26.2。** $X\subset\mathbf P^3_k$ 由 $T_0^2=0$ 定义。计算 $d=-2,-3$ 时 $H^2(X,\mathcal O_X(d))$ 的维数，并说明 $H^1$ 为何在任一扭数都消失。再给出一个仿射图上的非零幂零元，区别这个例子与光滑情形。

</div>

<div data-mb-exercise="ch26-ex03">

**练习 26.3。** 取 $X\subset\mathbf P^2_k$ 的方程 $f=T_0^2+T_1T_2$。在 $d=-3$ 时，令 $\alpha$ 对应于 $H^2(P,\mathcal O_P(-5))$ 中两个类
$$
[T_0^{-3}T_1^{-1}T_2^{-1}]-[T_0^{-1}T_1^{-2}T_2^{-2}]
$$
之差。先核对这个差确实来自 $H^1(X,\mathcal O_X(-3))$，再算 $\alpha$ 与 $T_0^2$ 的余类的迹配对。

</div>

<div data-mb-exercise="ch26-ex04">

**练习 26.4。** 设 $\operatorname{char}k\ne2$，取光滑三次曲线 $Y^2Z=X^3-XZ^2$。在 $Z=1$ 图上考虑 $\omega=dx/(2y)$，并在 $y=0$ 处利用微分方程改写。再在 $Y=1$ 图的无穷远点附近（坐标 $u=X/Y,v=Z/Y$）求出 $\omega$ 的表达式，检查它没有极点且在那里不为零。

</div>

<div data-mb-exercise="ch26-ex05">

**练习 26.5。** 将方程 $f$ 换成 $bf$，$b\in k^\times$，超曲面和两边的上同调空间都不变。在本章用方程定义连接映射的方法下，求迹和配对分别怎样改变。用 Čech 上链的提升与相除解释结果。

</div>
