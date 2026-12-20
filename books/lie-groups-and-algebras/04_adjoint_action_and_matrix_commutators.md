# 第四章　矩阵李群的伴随作用与交换子

设 $H=\begin{pmatrix}1&0\\0&-1\end{pmatrix}$。当 $s>0$ 很小时，$I+sH$ 把平面沿水平方向稍稍拉长，沿竖直方向稍稍压短。要让这对伸缩轴转过一个角度，能不能在左边乘一个旋转矩阵 $R$？这样做有个问题：当 $s=0$ 时，结果已经是 $R$，而不是尚未变形的 $I$。更合适的办法是先对输入施加 $R^{-1}$，做完原来的变形，再施加 $R$。这样得到 $R(I+sH)R^{-1}=I+sRHR^{-1}$，起点仍是 $I$，改变的是变形的速度。把这个办法用到一般的矩阵李群里，有两个问题：群内的共轭能否把单位元处的切向量留在原来的切空间里？如果施行共轭的矩阵本身也在运动，切向量又会以什么速度改变？

## 4.1 共轭怎样搬动切向量

记 $M_n(\mathbb R)$ 为全体 $n$ 阶实矩阵构成的空间，$\mathrm{GL}_n(\mathbb R)$ 为其中的可逆矩阵群，这里 $n\ge 1$。按“矩阵李群与单位元处的切向量”一章的曲线刻画，实矩阵李群 $G$ 的切空间 $\mathfrak g=T_I G$ 是 $M_n(\mathbb R)$ 的实线性子空间。矩阵 $Y$ 属于 $\mathfrak g$，当且仅当存在一条在零点附近定义、取值于 $G$ 的可微曲线 $\gamma$，满足 $\gamma(0)=I$、$\gamma'(0)=Y$。直线 $I+sY$ 未必留在 $G$ 里，因此要从这样一条群内曲线出发。

**命题 4.1（共轭保持切空间）。** 设 $G\subseteq\mathrm{GL}_n(\mathbb R)$ 为实矩阵李群，$\mathfrak g=T_I G$。对每个 $g\in G$，矩阵共轭 $Y\mapsto gYg^{-1}$ 限制在 $\mathfrak g$ 上，是从 $\mathfrak g$ 到自身的可逆实线性映射。

**证明。** 任取 $Y\in\mathfrak g$，按上一段的曲线刻画选取 $\gamma$。因为 $g,\gamma(s),g^{-1}$ 都属于 $G$，曲线 $\widetilde\gamma(s)=g\gamma(s)g^{-1}$ 仍取值于 $G$，且 $\widetilde\gamma(0)=I$。由
$$
\widetilde\gamma(s)-I=g\bigl(\gamma(s)-I\bigr)g^{-1}
$$
可得 $\widetilde\gamma'(0)=gYg^{-1}$。再用曲线刻画，这个速度属于 $\mathfrak g$。固定左右两个因子的矩阵乘法对 $Y$ 是线性的。对 $g^{-1}\in G$ 应用同样的论证，得到 $\mathfrak g$ 上的映射 $Y\mapsto g^{-1}Yg$；两种共轭复合后都还原 $Y$，因而互为逆映射。

这里用到的不只是共轭把曲线留在群里，还用到它固定 $I$。如果只把 $\gamma(s)$ 左乘 $g$，新曲线就从 $g$ 出发，求得的是 $g$ 处而不是 $I$ 处的切向量。

**定义 4.2（伴随作用）。** 设 $G\subseteq\mathrm{GL}_n(\mathbb R)$ 为实矩阵李群，$\mathfrak g=T_I G$。对任意 $g\in G$，定义
$$
\operatorname{Ad}_g:\mathfrak g\longrightarrow\mathfrak g,\qquad
Y\longmapsto gYg^{-1}.
$$
记 $\operatorname{End}(\mathfrak g)$ 为 $\mathfrak g$ 上全体实线性算子构成的空间，$\mathrm{GL}(\mathfrak g)$ 为其中的可逆算子群，乘法是复合。由命题 4.1，映射 $\operatorname{Ad}:g\mapsto\operatorname{Ad}_g$ 取值于 $\mathrm{GL}(\mathfrak g)$。若 $\mathfrak g=\{0\}$，这个群只有恒等算子。

**命题 4.3（伴随表示）。** 设 $G\subseteq\mathrm{GL}_n(\mathbb R)$ 为实矩阵李群，$\mathfrak g=T_I G$。则 $\operatorname{Ad}:G\to\mathrm{GL}(\mathfrak g)$ 是光滑群同态，即它是光滑的，并且
$$
\operatorname{Ad}_I=\mathrm{id}_{\mathfrak g},\qquad
\operatorname{Ad}_{gh}=\operatorname{Ad}_g\circ\operatorname{Ad}_h
\quad(g,h\in G).
$$

**证明。** 由定义 4.2，$IYI^{-1}=Y$ 给出第一式。对任意 $Y\in\mathfrak g$，由 $(gh)^{-1}=h^{-1}g^{-1}$ 得
$$
\operatorname{Ad}_{gh}(Y)=ghYh^{-1}g^{-1}
=\operatorname{Ad}_g\bigl(\operatorname{Ad}_h(Y)\bigr).
$$
因此是先作用 $h$，再作用 $g$，次序和矩阵乘法一致。

若 $\mathfrak g\ne\{0\}$，取 $\mathfrak g$ 的一组基，并把它扩充为 $M_n(\mathbb R)$ 的一组基。$\operatorname{Ad}_g$ 的每一列，都是某个基向量 $Y$ 的像 $gYg^{-1}$ 在 $\mathfrak g$ 中的坐标。取坐标是线性运算，而 $g^{-1}$ 的各项是以非零的 $\det g$ 为分母的有理函数，所以这些列随 $g$ 光滑变化。可逆算子是 $\operatorname{End}(\mathfrak g)$ 中行列式非零的开集，故 $\operatorname{Ad}$ 作为到 $\mathrm{GL}(\mathfrak g)$ 的映射也是光滑的。若 $\mathfrak g=\{0\}$，映射是常值的。

这样的线性作用称为伴随表示。表示所要求的是保留乘法，并不要求不同的群元素给出不同的算子。

## 4.2 零时刻的变化率

现在固定一个切向量 $Y$，让施行共轭的矩阵动起来。为使用第三章练习 3.5，先补足其相对闭性的假设。按定义 2.2，在单位元的某个环境开邻域 $U$ 内，$G\cap U$ 是连续函数的图像，可取 $U$ 为相应坐标中的乘积开集，因此 $G\cap U$ 在 $U$ 中闭。若 $g_j\in G$ 且 $g_j\to g\in\mathrm{GL}_n(\mathbb R)$，固定一个充分大的 $j_0$ 使 $g_{j_0}^{-1}g\in U$。于是 $g_{j_0}^{-1}g_j$ 最终在 $G\cap U$ 内，并收敛到 $g_{j_0}^{-1}g$，故 $g_{j_0}^{-1}g\in G$，从而 $g\in G$。

对 $X\in T_I G$，取一条过 $I$、初速度为 $X$ 的群内光滑曲线。应用第三章练习 3.5 及题解，得 $e^{tX}=\exp(tX)\in G$ 对每个 $t\in\mathbb R$ 成立。第三章命题 3.3 给出 $e^{(s+t)X}=e^{sX}e^{tX}$，并且该曲线在零点的导数为 $X$。特别地，$e^{tX}$ 的逆是 $e^{-tX}$；求共轭的变化率时，两个因子都要参与求导。

沿用“李括号与矩阵李代数”一章的约定：同阶实方阵 $U,V$ 的交换子为 $[U,V]=UV-VU$。

**命题 4.4（零点导数与交换子）。** 设 $G\subseteq\mathrm{GL}_n(\mathbb R)$ 为实矩阵李群，$\mathfrak g=T_I G$。对任意 $X,Y\in\mathfrak g$，
$$
\left.\frac{d}{dt}\right|_{t=0}\operatorname{Ad}_{\exp(tX)}(Y)
=[X,Y]\in\mathfrak g.
$$
此外，对任意 $g\in G$ 和 $Y,Z\in\mathfrak g$，
$$
\operatorname{Ad}_g([Y,Z])=[\operatorname{Ad}_g(Y),\operatorname{Ad}_g(Z)].
$$

**证明。** 因为 $X\in T_I G$，可用上面补足假设后得到的单参数子群结论。由定义 4.2，待求导的式子是 $e^{tX}Ye^{-tX}$。两侧的指数因子在零点都等于 $I$，导数分别是 $X$ 和 $-X$。乘积法则给出
$$
\left.\frac{d}{dt}\right|_{t=0}e^{tX}Ye^{-tX}
=XY+Y(-X)=XY-YX.
$$
为确认这个结果仍在 $\mathfrak g$ 中，注意对每个 $t\ne 0$，差商 $(\operatorname{Ad}_{\exp(tX)}(Y)-Y)/t$ 都在 $\mathfrak g$ 中：命题 4.1 保证第一项在其中，而 $\mathfrak g$ 是线性子空间。有限维矩阵空间的线性子空间是闭的，所以差商的极限也在 $\mathfrak g$ 中。这里并没有要求 $XY$ 和 $YX$ 各自属于 $\mathfrak g$。

最后，根据定义 4.2 展开右边的交换子，两项乘积中的 $g^{-1}g$ 都抵消，得到
$$
[gYg^{-1},gZg^{-1}]
=gYZg^{-1}-gZYg^{-1}=g[Y,Z]g^{-1}.
$$
这就是所需的括号保持性质。

**定义 4.5（小写伴随算子）。** 设 $G\subseteq\mathrm{GL}_n(\mathbb R)$ 为实矩阵李群，$\mathfrak g=T_I G$。对任意 $X\in\mathfrak g$，定义 $\operatorname{ad}_X\in\operatorname{End}(\mathfrak g)$ 为
$$
\operatorname{ad}_X(Y)=[X,Y]\qquad(Y\in\mathfrak g).
$$
它对 $Y$ 线性，且由命题 4.4 确实取值于 $\mathfrak g$。大写 $\operatorname{Ad}$ 的下标是群元素，小写 $\operatorname{ad}$ 的下标是切向量。两者都作用在同一个切空间上，但小写算子记录的是变化率，不要求可逆。

## 4.3 从初速度求出整条作用

一般来说，只知道一条曲线在零点的值和导数，并不足以恢复它。但这里时间可以分段：先走一段，再走一小段，相应的两个伴随算子可以复合。这样，在任意时刻求导，都能化成在零点求导。

**定理 4.6（伴随作用的指数公式）。** 设 $G\subseteq\mathrm{GL}_n(\mathbb R)$ 为实矩阵李群，$\mathfrak g=T_I G$。对每个 $X\in\mathfrak g$ 和每个 $t\in\mathbb R$，有算子等式
$$
\operatorname{Ad}_{\exp(tX)}=\exp(t\,\operatorname{ad}_X).
$$
左边先对 $n$ 阶矩阵取指数，右边则是 $\mathfrak g$ 上的算子指数。对 $A\in\operatorname{End}(\mathfrak g)$，后者由级数 $\exp(tA)=\sum_{k=0}^\infty t^k A^k/k!$ 给出，其中 $A^0=\mathrm{id}_{\mathfrak g}$。

**证明。** 若 $\mathfrak g=\{0\}$，两边都是这个空间上唯一的算子。以下设 $\mathfrak g\ne\{0\}$，记 $A=\operatorname{ad}_X$、$B(t)=\operatorname{Ad}_{\exp(tX)}$。因 $X\in T_I G$，4.2 节的单参数子群结论保证 $B(t)$ 对所有实数 $t$ 都有定义。由该子群的乘法公式及命题 4.3，
$$
B(0)=\mathrm{id}_{\mathfrak g},\qquad B(t+h)=B(t)B(h)
\quad(t,h\in\mathbb R).
$$
命题 4.4 给出 $B'(0)=A$：在 $\mathfrak g$ 的一组基上逐列求导，每一列都是相应基向量在 $A$ 下的像。因此
$$
B'(t)=\lim_{h\to0}B(t)\frac{B(h)-\mathrm{id}_{\mathfrak g}}{h}=B(t)A.
$$

要解出 $B(t)$，在右边乘上一个反向的指数。选定 $\mathfrak g$ 的基以后，算子指数就是实方阵的指数。上一章“矩阵指数与单参数子群”中，对任意实方阵 $M$，有 $\exp(sM)\exp(tM)=\exp((s+t)M)$ 和 $\exp(hM)=I+hM+o(h)$。应用到 $-A$，利用乘法公式拆开 $\exp(-(t+h)A)$ 再取差商，得到 $(\exp(-tA))'=-A\exp(-tA)$。于是
$$
\frac{d}{dt}\bigl(B(t)\exp(-tA)\bigr)
=B(t)A\exp(-tA)-B(t)A\exp(-tA)=0.
$$
各个矩阵坐标的导数都为零，所以乘积在整个实轴上等于它在零点的值 $\mathrm{id}_{\mathfrak g}$。再在右边乘 $\exp(tA)$，即 $\exp(-tA)$ 的逆，便得 $B(t)=\exp(tA)$。

## 4.4 平面旋转为什么给出两倍角

**例题 4.7（旋转在 $M_2(\mathbb R)$ 上的作用）。** 取 $G=\mathrm{GL}_2(\mathbb R)$，其切空间为 $\mathfrak g=M_2(\mathbb R)$。对任意 $\theta\in\mathbb R$，令
$$
R_\theta=\begin{pmatrix}\cos\theta&-\sin\theta\\
\sin\theta&\cos\theta\end{pmatrix}.
$$
求 $\operatorname{Ad}_{R_\theta}$ 在 $\mathfrak g$ 上的作用，并用定理 4.6 核对所得角度。

**解。** 首先，任意 $Y\in M_2(\mathbb R)$ 都可以用曲线 $I+sY$ 实现为切向量，因为 $\det(I+sY)$ 在 $s=0$ 处等于 $1$，在零点附近不为零。这由曲线刻画确认了所用的切空间。取
$$
J=\begin{pmatrix}0&-1\\1&0\end{pmatrix},\qquad
H=\begin{pmatrix}1&0\\0&-1\end{pmatrix},\qquad
S=\begin{pmatrix}0&1\\1&0\end{pmatrix}.
$$
$I,J,H,S$ 构成一组基：若它们的线性组合为零，比较两个对角元可知 $I,H$ 的系数都为零，再比较两个非对角元可知 $J,S$ 的系数也都为零。

由于 $R_\theta=\cos\theta\,I+\sin\theta\,J$，它与 $I,J$ 都交换，共轭固定这两个方向。记 $c=\cos\theta$、$s=\sin\theta$，直接计算另一个方向：
$$
R_\theta H R_\theta^{-1}
=\begin{pmatrix}c&s\\s&-c\end{pmatrix}
 \begin{pmatrix}c&s\\-s&c\end{pmatrix}
=\begin{pmatrix}c^2-s^2&2cs\\2cs&s^2-c^2\end{pmatrix}
=\cos(2\theta)H+\sin(2\theta)S.
$$
又因 $S=JH$ 且 $JS=-H$，共轭后的 $S$ 等于 $J(R_\theta H R_\theta^{-1})$，即 $-\sin(2\theta)H+\cos(2\theta)S$。所以在有序基 $(H,S)$ 下，这个二维子空间上的作用是转角 $2\theta$ 的标准旋转。特别地，平面转过 $\pi$ 时，伸缩轴虽然反向，所得变形却不变。

也可以从零点速度算出两倍角。由 $J^2=-I$，把矩阵指数级数分成奇偶项，得到 $R_\theta=\exp(\theta J)$。矩阵乘法给出 $JH=S$、$HJ=-S$、$JS=-H$、$SJ=H$，故
$$
[J,H]=2S,\qquad [J,S]=-2H.
$$
$\operatorname{ad}_J$ 在 $I,J$ 上为零；在 $\operatorname{span}_{\mathbb R}\{H,S\}$ 上，记其限制为 $A$，则 $A^2=-4\,\mathrm{id}$。算子指数的偶数项和奇数项分别给出
$$
\exp(\theta A)=\cos(2\theta)\,\mathrm{id}+\tfrac12\sin(2\theta)\,A.
$$
由定理 4.6，这正是上面算出的作用。

这里的 $R_\theta$ 是作为 $\mathrm{GL}_2(\mathbb R)$ 的元素，在整个 $M_2(\mathbb R)$ 上施行共轭。如果改用较小的群，既要重新确定切空间，也要分清哪些群元素能由指数得到。

**例题 4.8（边界反例：零变化率不保证整个群作用平凡）。** 设 $O(2)=\{Q\in\mathrm{GL}_2(\mathbb R):Q^{\mathsf T}Q=I\}$，$\mathfrak o(2)=T_I O(2)$。证明对每个 $X\in\mathfrak o(2)$，$\operatorname{ad}_X=0$，但 $O(2)$ 中仍有元素在 $\mathfrak o(2)$ 上的伴随作用不是恒等算子。

**解。** 正交矩阵的乘积仍正交，逆矩阵是转置。设 $u$ 为正交矩阵的首列，则它是单位向量，第二列只能是 $Ju$ 或 $-Ju$。按行列式的符号分开，每一类都通过首列与单位圆一一对应，第二列由首列线性确定。这给出两个互不相交的光滑圆，矩阵乘法与逆在其上仍光滑，因而 $O(2)$ 是实矩阵李群。

若 $\gamma$ 是 $O(2)$ 中从 $I$ 出发的可微曲线，令 $Y=\gamma'(0)$。对 $\gamma(t)^{\mathsf T}\gamma(t)=I$ 在零点求导，得到 $Y^{\mathsf T}+Y=0$。每个二阶实反对称矩阵都形如 $aJ$；反过来，对任意 $a\in\mathbb R$，$aJ$ 是正交曲线 $t\mapsto R_{at}$ 在零点的导数。因此 $\mathfrak o(2)=\mathbb R J$。这个空间里任意两个矩阵都交换，故所有 $\operatorname{ad}_X$ 都为零。

然而，反射矩阵 $F=\operatorname{diag}(1,-1)$ 属于 $O(2)$，且 $F^{-1}=F$。矩阵相乘给出 $FJF^{-1}=-J$，所以 $\operatorname{Ad}_F$ 在 $\mathfrak o(2)$ 上不是恒等。定理 4.6 在这里仍然成立：$aJ$ 的指数是旋转 $R_a$，它固定 $J$。反射的行列式为 $-1$，而这些指数的行列式都为 $1$。零点导数控制了指数曲线上的作用，却没有把反射也算进去。

## 习题

[查看本章题解](SOLUTIONS.md#第四章)

<div data-mb-exercise="ch04-ex01">

**练习 4.1。** 在 $G=\mathrm{GL}_2(\mathbb R)$ 中取 $D=\operatorname{diag}(a,b)$，其中 $a,b\in\mathbb R\setminus\{0\}$。求 $\operatorname{Ad}_D$ 对任意 $Y=\begin{pmatrix}p&q\\r&s\end{pmatrix}$ 的作用，并分别在 $a=b$ 和 $a\ne b$ 时求出所有不动矩阵。再令 $D(t)=\operatorname{diag}(e^t,e^{-t})$，从所得公式求零点导数，与 $[H,Y]$ 比较，其中 $H=\operatorname{diag}(1,-1)$。

</div>

<div data-mb-exercise="ch04-ex02">

**练习 4.2。** 在 $\mathrm{GL}_2(\mathbb R)$ 中取 $N=\begin{pmatrix}0&1\\0&0\end{pmatrix}$。证明 $\operatorname{ad}_N^3=0$，但 $\operatorname{ad}_N^2\ne 0$。用定理 4.6 把 $\operatorname{Ad}_{\exp(tN)}(Y)$ 写成 $t$ 的多项式，其中 $t\in\mathbb R$、$Y\in M_2(\mathbb R)$，再用矩阵乘法直接核对。

</div>

<div data-mb-exercise="ch04-ex03">

**练习 4.3。** 设 $G\subseteq\mathrm{GL}_n(\mathbb R)$ 是实矩阵李群，$X,Y\in T_I G$。证明以下三条等价：

1. $[X,Y]=0$。
2. 对每个 $t\in\mathbb R$，$\operatorname{Ad}_{\exp(tX)}(Y)=Y$。
3. 对每个 $s,t\in\mathbb R$，$\exp(tX)\exp(sY)=\exp(sY)\exp(tX)$。

第二条中的“每个 $t$”能否换成“某个非零 $t$”而仍与第一条等价？

</div>

<div data-mb-exercise="ch04-ex04">

**练习 4.4。** 对任意整数 $n\ge 1$，求 $G=\mathrm{GL}_n(\mathbb R)$ 的伴随表示的核，也就是所有满足 $\operatorname{Ad}_g=\mathrm{id}_{T_I G}$ 的 $g\in G$。可用矩阵单位 $E_{ij}$ 测试；它只有第 $(i,j)$ 项为 $1$，其余项均为 $0$。

</div>

<div data-mb-exercise="ch04-ex05">

**练习 4.5。** 设 $G\subseteq\mathrm{GL}_n(\mathbb R)$ 是实矩阵李群，$\mathfrak g=T_I G$。证明：如果 $G$ 中每个元素都能写成若干个 $\exp(X)$ 的有限乘积，其中各个 $X$ 都取自 $\mathfrak g$，那么 $\ker\operatorname{Ad}=Z(G)$，其中 $Z(G)$ 是与 $G$ 的每个元素都交换的群元素所成的集合。可先证明 $g\exp(X)g^{-1}=\exp(\operatorname{Ad}_g(X))$。利用例题 4.8 的群说明，去掉有限乘积的假设后，等式可能不成立。

</div>
