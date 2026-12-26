# 第二百三十一章　基本构造中的有限迹投影与酉混合判据

上一章在作用子群的交叉积中，通过陪集逃逸直接构造了相对混合酉元序列。本章说明在同一基本构造的矩阵模型中，即使被测试的子代数不再具有作用子群结构，仍可得到一个重要的交织判据：不存在与该子代数交换的非零有限迹投影，当且仅当可以寻找酉元使任意固定左右元素的条件期望都趋零。证明不再依赖群作用的轨道组合，而是把有限个 Jones 投影乘积组成一个正有限迹测试算子，并对它的酉共轭轨道取平方空间凸包。该凸包的最小范数元素若非零，就产生所需的有限迹交换投影。反过来，有限迹投影可用有限陪集矩阵角逼近，从而排除混合序列。

## 231.1　设定及基本构造中的平方范数

设 $G$ 概率保测作用于标准概率空间 $(X,\mu)$，$M=A\rtimes_\gamma G$，$A=L^\infty(X,\mu)$。给定子群 $K\le G$，令 $Q=A\rtimes K$（视为 $M$ 中由 $A,u_k$ 生成的子代数），$E_Q:M\to Q$ 为保迹正规期望。第 226 章给基本构造
$$
\mathcal C=\langle M,e_Q\rangle=B(\ell^2(I))\bar\otimes Q,\qquad I=G/K,
$$
半有限迹记为 $\operatorname{Tr}_{\mathcal C}=\operatorname{Tr}$。本章令 $P\subseteq M$ 为任意含幺 von Neumann 子代数，不要求它来自群子群。$\|\cdot\|_2$ 表示原迹 $\tau$ 的平方范数，$\|\cdot\|_{2,\operatorname{Tr}}$ 表示基本构造的平方范数。

**命题 231.1（有限角在基本构造平方空间中的逼近）。** 对任意 $S\in\mathcal C$ 满足 $\operatorname{Tr}(S^*S)<\infty$，有
$$
\|S\|_{2,\operatorname{Tr}}^2=\sum_{i,j\in I}\|S_{ij}\|_{2,\tau_Q}^2 .
\tag{231.1}
$$
特别地，令 $P_F=\sum_{i\in F}E_{ii}\otimes1$，随有限集合 $F$ 增大穷尽 $I$，
$$
\|S-P_FSP_F\|_{2,\operatorname{Tr}}\longrightarrow0 .
\tag{231.2}
$$
因此 $L^2(\mathcal C,\operatorname{Tr})$ 可识别为全部 $I\times I$ 指标上的 $L^2(Q)$ 平方可和向量族。

**证明。** 定理 226.5 证明中的公式 $\operatorname{Tr}(S^*S)=\sum_{i,j}\tau_Q(S_{ij}^*S_{ij})$ 即为 (231.1)。有限角截断精确保留 $F\times F$ 中的矩阵项，其余置零；故误差平方为 (231.1) 中相应尾和，随 $F$ 穷尽趋零。对于 $L^2(\mathcal C,\operatorname{Tr})$ 的完备化，有限矩阵在平方范数中稠密，而每个有限矩阵项可在 $L^2(Q)$ 内由 $Q$ 中元素逼近。故 (231.1) 的等距识别延拓到所述全部平方可和向量族。证毕。

**引理 231.2（有界正凸包的平方极限）。** 若 $S_n\in\mathcal C$ 满足 $0\le S_n\le c1$，且在 $\operatorname{Tr}$ 的平方空间中收敛到向量 $\xi$，则 $\xi$ 由某个 $S\in\mathcal C$ 表示，满足 $0\le S\le c1$ 且 $\operatorname{Tr}(S^2)<\infty$。

**证明。** 有界正序区间 $[0,c1]$ 在 von Neumann 代数的超弱拓扑中紧：其为 Banach–Alaoglu 球上的超弱闭子集，并且由正锥闭性保持上下界。取子网 $S_n$ 超弱收敛到某个 $S$，仍满足该上下界。由 (231.1)，原平方收敛使每个固定矩阵项 $(S_n)_{ij}$ 在 $L^2(Q)$ 中趋向 $\xi_{ij}$。另一方面矩阵项读取正规，所以同一子网的矩阵项超弱趋向 $S_{ij}$。对任意 $q\in Q$ 施加正常泛函 $a\mapsto\tau_Q(q^*a)$，由两种收敛分别得到
$$
\tau_Q(q^*S_{ij})=\langle q,\xi_{ij}\rangle_{2,\tau_Q}.
$$
因为 $Q$ 向量稠密于 $L^2(Q)$，故 $S_{ij}$ 恰表示 $\xi_{ij}$。平方和有限由 $\xi$ 属于平方空间而知，(231.1) 的非负求和公式应用于 $S$，得 $\operatorname{Tr}(S^*S)<\infty$，且所有坐标吻合即 $S$ 表示 $\xi$。$S$ 自伴正，故结论成立。证毕。

## 231.2　由有限原代数测试构造正算子

给有限非空集合 $D\subseteq M$，令
$$
T_D=\sum_{x\in D}x e_Q x^*\in\mathcal C .
$$
它正且有界，由定理 226.5 的公式，$\operatorname{Tr}(T_D)=\sum_{x\in D}\|x\|_2^2<\infty$。因为 $T_D^2\le\|T_D\|T_D$，也有 $T_D\in L^2(\mathcal C,\operatorname{Tr})$。

**命题 231.3（凸包测试内积公式）。** 对任意 $u\in U(P)$，
$$
\langle T_D,u T_Du^*\rangle_{2,\operatorname{Tr}}
=\sum_{x,y\in D}\|E_Q(x^*uy)\|_2^2 .
\tag{231.3}
$$

**证明。** 首先由 (226.7) 的 Jones 正乘积迹式，按定理 224.4 的相同极化论证，对任意 $a,b\in M$ 有 $\operatorname{Tr}(a e_Q b)=\tau(ba)$；这个乘积位于迹可积线性域。展开内积的单项为
$$
\operatorname{Tr}(x e_Qx^*u y e_Qy^*u^*)
=\operatorname{Tr}(x E_Q(x^*u y)e_Q y^*u^*).
$$
其中使用 $e_Q z e_Q=E_Q(z)e_Q$。应用刚才的迹公式，所得等于
$$
\tau(y^*u^*x E_Q(x^*uy))
=\tau(E_Q(x^*uy)^*E_Q(x^*uy)).
$$
最后一步由 $E_Q$ 的保迹和双模性得，等于相应的迹平方范数。所有这些项迹有限（有界系数夹入 $e_Q$），有限求和得 (231.3)。证毕。

## 231.3　最近凸包元素产生有限迹交换投影

考虑如下有限测试性质：对每个有限非空 $D\subseteq M$ 以及每个 $\varepsilon>0$，存在 $u\in U(P)$ 使
$$
\sum_{x,y\in D}\|E_Q(x^*uy)\|_2^2<\varepsilon.
\tag{231.4}
$$

**定理 231.4（没有有限迹交换投影推出有限测试消失）。** 若 $P'\cap\mathcal C$ 不含非零有限 $\operatorname{Tr}$ 迹投影，则 (231.4) 成立。

**证明。** 作反证，假设存在有限 $D$ 和 $\varepsilon>0$，使任意 $u\in U(P)$ 对应的和均至少为 $\varepsilon$。令 $T=T_D$ 并取平方空间闭凸包
$$
C=\overline{\operatorname{conv}}^{\|\cdot\|_{2,\operatorname{Tr}}}
\{uTu^*:u\in U(P)\}.
$$
由命题 231.3，对其中的酉轨道元素，有 $\langle T,uTu^*\rangle_{2,\operatorname{Tr}}\ge\varepsilon$，读数为实数，故对有限凸组合及平方闭包仍成立（固定 $T$ 的内积是平方连续线性泛函）。于是 $0\notin C$。

Hilbert 空间中闭凸非空集合存在唯一最小范数向量 $S\in C$。酉共轭 $z\mapsto uzu^*$ 保持半有限迹平方范数，且对任意 $u\in U(P)$ 置换原始酉轨道，故保持 $C$，由唯一性 $uSu^*=S$ 于平方空间中成立。由于 $S$ 是 $uTu^*$ 的有限凸组合的平方极限，所有这些组合均满足 $0\le z\le\|T\|1$，由引理 231.2，$S$ 实际表示为 $\mathcal C$ 中有界正元、$\operatorname{Tr}(S^2)<\infty$。且 $S\ne0$ 因 $0\notin C$。

平方空间相等由忠实迹推出有界算子相等，所以 $S$ 与全部 $u\in U(P)$ 交换；因 $P$ 由酉元生成，$S\in P'\cap\mathcal C$。取严格正数 $\eta$ 使谱投影 $p=\mathbf1_{[\eta,\infty)}(S)$ 非零（存在因为 $S\ge0,S\ne0$）。谱演算在相对交换子中进行，故 $p$ 也在 $P'\cap\mathcal C$，并且 $\eta^2p\le S^2$，因而
$$
\operatorname{Tr}(p)\le\eta^{-2}\operatorname{Tr}(S^2)<\infty.
$$
这产生所禁止的非零有限迹投影，矛盾。故 (231.4) 对全部有限测试成立。证毕。

## 231.4　混合序列排除有限迹交换投影

**定理 231.5（相对混合序列的反向判据）。** 若存在 $v_n\in U(P)$ 使
$$
\|E_Q(xv_n y)\|_2\to0\qquad(x,y\in M),
\tag{231.5}
$$
则 $P'\cap\mathcal C$ 中没有非零有限迹投影。

**证明。** 假设有这样的投影 $p$，故 $0<\operatorname{Tr}(p)=\|p\|_{2,\operatorname{Tr}}^2<\infty$，且 $v_n p v_n^*=p$ 对全部 $n$ 成立。对有限 $F\subseteq I=G/K$，记 $T=P_F p P_F$。这是有限陪集角的正有界算子，由命题 231.1，$\|p-T\|_{2,\operatorname{Tr}}$ 可随 $F$ 增大而任意小，且 $\|T\|\le1$、$\|T\|_{2,\operatorname{Tr}}\le\|p\|_{2,\operatorname{Tr}}$。

对固定有限 $F$，记 $W_n=P_F v_n P_F$。由 (226.4)，它的 $(i,j)$ 项（$i,j\in F$）为
$$
(W_n)_{ij}=E_Q(u_{r_i}^* v_n u_{r_j}).
$$
故 (231.5) 对有限个这些测试成立，由 (231.1)，$\|W_n\|_{2,\operatorname{Tr}}\to0$。

利用 $T=P_FTP_F$ 及迹性，可在有限角中计算
$$
\begin{aligned}
\langle T,v_n T v_n^*\rangle_{2,\operatorname{Tr}}
&=\operatorname{Tr}(T W_n T W_n^*)\\
&=\|T^{1/2}W_n T^{1/2}\|_{2,\operatorname{Tr}}^2\\
&\le\|T\|^2\|W_n\|_{2,\operatorname{Tr}}^2\to0 .
\end{aligned}
$$
这里第一步因 $T$ 左右支撑都在 $P_F$ 中，取迹时可再压到该角；第二步用迹循环等式，最后一步用平方范数的左右有界乘法估计。

另一方面，酉共轭保持平方范数，故对任意 $n$，
$$
\begin{aligned}
&|\langle p,v_n p v_n^*\rangle_{2,\operatorname{Tr}}
-\langle T,v_n T v_n^*\rangle_{2,\operatorname{Tr}}|\\
&\hspace{2em}\le
\|p-T\|_{2,\operatorname{Tr}}\big(\|p\|_{2,\operatorname{Tr}}+\|T\|_{2,\operatorname{Tr}}\big).
\end{aligned}
$$
取足够大的固定有限 $F$，使右边小于 $\operatorname{Tr}(p)/2$。但第一内积因 $v_n p v_n^*=p$ 恒为 $\operatorname{Tr}(p)$，第二内积随 $n$ 趋零，二者的差将趋向严格正的 $\operatorname{Tr}(p)$，矛盾。故不存在这种投影。证毕。

## 231.5　可数测试的对角化及等价结论

**推论 231.6（有限迹投影—混合酉元等价判据）。** 在上述基本构造中，下列三个条件等价：

1. $P'\cap\mathcal C$ 不存在非零有限迹投影。
2. 有限测试性质 (231.4) 成立。
3. 存在 (231.5) 的相对混合酉元序列。

**证明。** 1 推 2 为定理 231.4，3 推 1 为定理 231.5。证明 2 推 3。迹平方 Hilbert 空间 $L^2(M,\tau)=\ell^2(G)\otimes L^2(X,\mu)$ 可分（$G$ 可数且 $X$ 为标准概率空间）。因此 $M$ 算子范数单位球作为该可分度量空间的子空间，也具有迹平方范数意义下的可数稠密子集 $\{x_1,x_2,\ldots\}$，每个 $x_j$ 算子范数不超过一。

利用 2，对 $D_n=\{x_1,\ldots,x_n\}$、阈值 $1/n$ 选 $v_n\in U(P)$，使 (231.4) 成立。对于任意固定的 $i,j$，最终 $i,j\le n$，故 $\|E_Q(x_i^*v_n x_j)\|_2^2<1/n\to0$。给任意单位球中的 $x,y$，选 $x_i,x_j$ 逼近 $x^*,y$，从而 $\|x-x_i^*\|_2$ 与 $\|y-x_j\|_2$ 任意小。利用乘法估计及期望平方收缩性，
$$
\|E_Q(xv_n y)-E_Q(x_i^*v_n x_j)\|_2
\le\|x-x_i^*\|_2+\|y-x_j\|_2 .
$$
这里使用 $\|y\|,\|x_i^*\|\le1$ 与酉元范数一。令近似误差任意小、再利用固定测试趋零，得到 (231.5) 对单位球中的 $x,y$ 成立。对任意有界的 $x,y\in M$ 先分别缩放到单位球，再由线性性得到一般情形。证毕。

这正是基本构造中有限迹不变投影与相对混合酉元之间的核心联系。它通过凸包最近元素把“所有酉元的混合误差有统一正下界”转化为一个与原子代数交换的确切投影。相比第 230 章的群特例，本章允许 $P$ 为任意含幺子代数，但仍使用第 226 章已建立的具体陪集基本构造；这里不预先调用更一般的带角交织定理。

## 习题

[查看本章题解](SOLUTIONS.md#第二百三十一章)

<div data-mb-exercise="ch231-ex01">

**练习 231.1（Jones 测试算子的迹）。** 若 $D=\{x,y\}$，$x\ne y$ 且 $\|x\|_2^2=2,\|y\|_2^2=3$，求 $T_D$ 的基本构造迹，并证明其属于基本构造平方空间。

</div>

<div data-mb-exercise="ch231-ex02">

**练习 231.2（单项凸包测试）。** 若 $D=\{1_M\}$，根据 (231.3) 求 $\langle e_Q,u e_Qu^*\rangle_{2,\operatorname{Tr}}$。若 $u$ 属于 $Q$ 的酉群，此读数为多少？

</div>

<div data-mb-exercise="ch231-ex03">

**练习 231.3（正有限能量算子的谱投影）。** 若 $S\in\mathcal C$ 正且 $\operatorname{Tr}(S^2)=7$，计算其谱投影 $p=\mathbf1_{[1/2,\infty)}(S)$ 的迹上界。

</div>

<div data-mb-exercise="ch231-ex04">

**练习 231.4（有限角近似误差）。** 若 $p$ 是 $\operatorname{Tr}(p)=4$ 的投影，$T=P_FpP_F$ 且 $\|p-T\|_{2,\operatorname{Tr}}\le1/10$，利用定理 231.5 的内积估计给出两个内积之差的统一上界。

</div>

<div data-mb-exercise="ch231-ex05">

**练习 231.5（对角化序列的固定测试）。** 若 $v_n$ 按推论 231.6 的证明对 $D_n$ 选择，说明在固定的 $i,j$ 满足 $i,j\le n$ 时，$\|E_Q(x_i^*v_n x_j)\|_2$ 为什么严格小于 $1/\sqrt n$。

</div>
