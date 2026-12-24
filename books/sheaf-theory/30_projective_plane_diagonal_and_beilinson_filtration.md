# 第三十章　从射影平面的两个对角方程得到三列分解

射影直线的对角线由一条方程切出。到了射影平面，两点相等需要两个局部条件，但找不到一对在所有仿射图里都能当作普通函数的方程。与其勉强拼一对函数，不如先构造一个秩二向量丛里的截面：它的消失恰好表示两条直线相同。此后，局部的两方程 Koszul 复形就能整体粘合。沿第二因子推回这份复形，我们会看清一个相干层由哪三列上同调参与重建，也会看见移位为什么不能省略。

## 30.1　两条直线何时给出一个零截面

固定域 $k$，令 $V$ 为三维 $k$ 向量空间，$X=\mathbf P(V)$ 参数化 $V$ 当中的一维子空间。记 $\mathcal L=\mathcal O_X(-1)$ 为万有子线丛，并置 $Q=(V\otimes_k\mathcal O_X)/\mathcal L$。在 $X\times X$ 上，用 $\pi_1,\pi_2$ 表示两投影，用 $F\boxtimes G=\pi_1^*F\otimes\pi_2^*G$ 表示外张量积。自然复合
$$
\pi_1^*\mathcal L\ \longrightarrow\ V\otimes_k\mathcal O_{X\times X}\ \longrightarrow\ \pi_2^*Q
\tag{30.1}
$$
是 $\mathcal O(1)\boxtimes Q$ 的截面 $s$。在一对直线上取值，第一条直线若落在第二条直线内，它在商空间的像才为零。

**命题 30.1（对角线的向量丛分解）。** 记 $\Delta\subset X\times X$ 为对角线，则 $s$ 的 Koszul 复形给出正合列
$$
0\longrightarrow \mathcal O(-2)\boxtimes\det Q^\vee
 \longrightarrow \mathcal O(-1)\boxtimes Q^\vee
 \longrightarrow \mathcal O\boxtimes\mathcal O
 \longrightarrow \mathcal O_\Delta\longrightarrow0 .
\tag{30.2}
$$

**证明。** 在两点都落入同一标准仿射图时，分别把它们写成 $[1:x_1:x_2]$、$[1:y_1:y_2]$（其它标准图只需置换坐标）。第二条直线的商空间有以余下两个坐标轴为基的标架。式 (30.1) 的两个分量是 $x_1-y_1,\ x_2-y_2$，它们一同生成对角线的理想。将 $y_1,y_2$ 换成它们与 $x_1,x_2$ 的差，这两个函数就是独立多项式变量，故为正则序列。对两个正则元 $f,g$，由 $fa+gb=0$ 模掉 $f$ 得 $b=fc$，再消去 $f$ 得 $a=-gc$；所以 Koszul 中间项恰好正合，最左箭头单射、最右余核为模掉两个方程。任一对角点都落在上述某张图内；不在对角线上的点，至少一个截面分量在局部环里可逆，Koszul 复形便可由该方向收缩、没有同调。局部正合与截面的坐标无关，所取的外幂正是 (30.2) 中的两个向量丛。$\square$

对 $0\to\mathcal L\to V\otimes\mathcal O\to Q\to0$ 取对偶与行列式，分别得到
$$
0\longrightarrow Q^\vee\longrightarrow V^\vee\otimes_k\mathcal O
 \longrightarrow\mathcal O(1)\longrightarrow0,\qquad
\det Q^\vee=\mathcal O(-1)\otimes_k\det V^\vee .
\tag{30.3}
$$
这里保留了常数线 $\det V^\vee$，并未暗中固定体积基。余切丛有 $\Omega_X^1\simeq Q^\vee\otimes\mathcal L$：微扰一条直线的切向量是一张从该线到商空间的线性映射，此识别在标准图上由自由改变两个仿射坐标得到，并在更换线的标架时按 $\operatorname{Hom}(\mathcal L,Q)$ 过渡。于是也可以把 $Q^\vee,\det Q^\vee$ 写成 $\Omega^1_X(1),\Omega^2_X(2)$。

## 30.2　把对角线送回去，得到三列过滤

定义 $G_0=\mathcal O$、$G_1=Q^\vee$、$G_2=\det Q^\vee$，并记 $F(-r)=F\otimes\mathcal O(-r)$。对任意相干层 $F$，将 (30.2) 张量 $\pi_1^*F$ 仍是一个分解。原因不是 $F$ 平坦，而是对角线的两个方程相对于第二因子是独立变量：在前一小节的共同图上，$\pi_1^*F$ 的模是把 $F$ 的第一图模 $M$ 加入多项式变量 $y_1,y_2$。换成 $y_i-x_i$ 后，第一个变量在 $M[y_1,y_2]$ 上乘法单射，模去后第二个仍单射。即使 $M$ 带挠，此论证也成立。不在对角线时仍有局部收缩。张量后右端正是 $\Delta_*F$。

**定理 30.2（三列 Beilinson 过滤）。** 在 $D^b_{\rm coh}(X)$ 中，相干层 $F$ 可由三个按列过滤的片段重建；第 $r$ 列的相继商为
$$
R\Gamma\bigl(X,F(-r)\bigr)\otimes_k G_r[r],\qquad 0\le r\le2.
\tag{30.4}
$$
具体地，取线丛扭转的 Čech 复形作纵列，取 (30.2) 的映射作横向微分，赋予总复形的标准交替符号。对应谱序列的第一页在列 $-r$、行 $q$ 为 $H^q(X,F(-r))\otimes_kG_r$，总次数是 $q-r$。它收敛到放在次数零的 $F$；这并不宣称总复形是三列的直和，也不宣称第一页已经退化。

**证明。** 以 $K^{-r}=\mathcal O(-r)\boxtimes G_r$ 表示 (30.2) 的分解项。在第二因子的任一标准仿射开集上，第一因子的三个标准开集及其交叠和该开集的乘积都仿射。因而对 $\pi_1^*F\otimes K^\bullet$ 用相干层的仿射无环性做逐列 Čech 分解，就得到 $R\pi_{2*}(\pi_1^*F\otimes K^\bullet)$ 的有界总复形。每列的截面计算在第一因子上只涉及 $F(-r)$；第二因子上张量 $G_r$ 的局部自由模。取一个仿射开集 $U$ 时，这可直接从仿射积上的截面张量读出，并与第二因子的限制相容。于是第 $-r$ 列就是 (30.4) 的代表。总复形代表 $R\pi_{2*}\Delta_*F=F$：限制到这样的仿射开集 $U$，对角线的逆像同构于 $U$，高次上同调消失，零次截面就是 $F(U)$。按复形列从 $0$ 向左逐列加入，所得有限过滤及它的谱序列给出结论。$\square$

**推论 30.3（三条线丛足够生成）。** $\mathcal O(-1),\mathcal O,\mathcal O(1)$ 生成 $D^b_{\rm coh}(X)$，这里“生成”指取有限直和、移位和锥。整体张量 $\mathcal O(1)$ 后，$\mathcal O,\mathcal O(1),\mathcal O(2)$ 也生成。

**证明。** 射影概形上相干层的上同调有限维。每个 $R\Gamma$ 在域上可按选定的补空间裂成有限维上同调的移位。故 (30.4) 中的各项由三个 $G_r$ 生成；再利用 (30.3)，这三个 $G_r$ 分别从 $\mathcal O,\mathcal O(1),\mathcal O(-1)$ 获得。对一般有界相干复形，依次截断到各个相干上同调层。最后张量一个线丛是等价，其逆是张量对偶线丛。$\square$

## 30.3　读列之前，先数清齐次 Laurent 单项式

设 $W=V^\vee$，取齐次坐标 $X_0,X_1,X_2$ 为 $W$ 的基。有三图 Čech 计算
$$
H^0(X,\mathcal O(d))=
\begin{cases}
\operatorname{Sym}^d W,& d\ge0,\\
0,&d<0,
\end{cases}
\qquad H^1(X,\mathcal O(d))=0 .
\tag{30.5}
$$
$H^2$ 有由总次数为 $d$、三个指数皆负的 Laurent 单项式构成的基；当 $d\le-3$ 时维数为 $\binom{-d-1}{2}$，否则为零。证明按单项式拆分 Čech 复形。设某个单项式的负指数集合是 $N$，那么只要一个交叠的下标集合含 $N$，该单项式就出现一次。若 $N$ 为空，这是三顶点全单形的非增广余链，只有零次上同调；若 $N$ 非空但不满，任选一个不在 $N$ 的顶点，在允许的下标集合间加入和删除它得到带交替号的收缩；若 $N$ 包含全部三个下标，仅留下最高的三重交叠。最后的维数来自在三个负指数中各加一后，数三个非负指数和为 $-d-3$ 的解。

**例 30.4。** 取 $F=\mathcal O$。式 (30.5) 使 $F(-1)$ 和 $F(-2)$ 的列全部消失；式 (30.4) 只剩 $k\otimes\mathcal O$。取一条由非零线性形式 $\ell$ 定义的直线 $L\subset X$，则由 $0\to\mathcal O(-1)\xrightarrow{\ell}\mathcal O\to\mathcal O_L\to0$ 以及 (30.5)，可知 $H^0(\mathcal O_L)=k$、$H^1(\mathcal O_L(-2))=k$，其余三列所涉上同调均为零。后一项来自 $H^2(\mathcal O(-3))$，总次数为 $-1$，并未给 $\mathcal O_L$ 多出负度上同调；它给的是重建直线层所需的关系项。对应的有限过滤有两片，因而必须保留两者之间的连接态射。

这套用对角线重建相干层的办法来自 [Beilinson 的原论文](https://geodesic.mathdoc.fr/item/FAA_1978_12_3_a9/)；本章只在射影平面上证明了所用结果。

## 习题

[查看本章题解](SOLUTIONS.md#第三十章)

<div data-mb-exercise="ch30-ex01">

**练习 30.1。** 在第一因子 $X_0\ne0$、第二因子 $Y_1\ne0$ 的乘积图里，分别以 $[1:x_1:x_2]$ 和 $[y_0:1:y_2]$ 表示两条直线。求 (30.1) 的两个分量，直接证明它们给出对角线环 $k[x_1,x_1^{-1},x_2]$，并验证这两条关系可用作 Koszul 分解的正则序列。

</div>

<div data-mb-exercise="ch30-ex02">

**练习 30.2。** 用 (30.3) 计算 $Q^\vee$、$Q^\vee(-1)$、$Q^\vee(1)$ 的全体上同调。把 $H^0(X,Q^\vee(1))$ 写成 $W\otimes W$ 的具体子空间，说明在特征二时描述仍成立。

</div>

<div data-mb-exercise="ch30-ex03">

**练习 30.3。** 对 $p=[1:0:0]$ 的点层 $k(p)$，写出 (30.4) 所得三项局部自由分解。给出从 $Q^\vee$ 到 $\mathcal O$ 的映射，并在 $X_0\ne0$ 的图上写出它的两个分量，验证余核确为点层而不是线层。

</div>

<div data-mb-exercise="ch30-ex04">

**练习 30.4。** 取 $F=\mathcal O(1)$，用 (30.5) 求 (30.4) 的非零各列，再辨认所得短正合列。指出列间微分在一点上如何由该点代表的直线确定。

</div>

<div data-mb-exercise="ch30-ex05">

**练习 30.5。** 对 $F=\mathcal O(-1)$ 只剩下哪一列？写出 Čech 模型里保留下来的一个齐次 Laurent 基向量和它的总次数，解释为何这条线丛最终仍集中于零度。

</div>
