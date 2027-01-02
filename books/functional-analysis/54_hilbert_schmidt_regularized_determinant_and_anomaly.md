# 第五十四章　二阶正规化 Fredholm 行列式

Hilbert–Schmidt 算子本身不必属于迹类，如对角元为 $1/j$ 的算子所示，普通 Fredholm 行列式不能从迹类直接连续延拓至 Hilbert–Schmidt 类。在有限维行列式中引入指数修正，消去一阶项后，剩余扰动属于迹类。本章据此定义二阶正规化 Fredholm 行列式，证明其连续性、整性、非零判据、带修正因子的乘法公式和局部解析表达。

## 54.1 二阶正规化行列式的定义与连续性

沿用第五十二章记号 $D(T)=\det_F(I+T)$，其定义域为迹类 $\mathcal S_1$。对 $T\in\mathcal S_2$，定义
$$
 R(T)=(I+T)e^{-T}-I
     =\sum_{k=2}^\infty\frac{(-1)^{k-1}(k-1)}{k!}\,T^k .
$$
这是将有界算子的指数幂级数与 $I+T$ 相乘并按次数整理所得的恒等式：常数项抵消，线性项也消失。由于 $T^2\in\mathcal S_1$，理想估计给出所有 $k\ge2$ 的界
$$
 \|T^k\|_1\le\|T\|^{k-2}\|T\|_2^2.
$$
因而上述级数在迹范数下绝对收敛，$R(T)$ 是迹类。于是定义二阶正规化 Fredholm 行列式
$$
 D_2(T)=\det\nolimits_2(I+T):=D(R(T)).
$$
这一定义不要求 $T$ 本身属于迹类。关于正规化行列式的系统理论，见 [Simon 的原论文](https://www.sciencedirect.com/science/article/pii/0001870877900573)。

**定理 54.1（连续性与有限维兼容）。** $D_2$ 在 $\mathcal S_2$ 范数下连续，且对每个固定 $T\in\mathcal S_2$，$z\mapsto D_2(zT)$ 是整函数。若 $T$ 已是迹类，则
$$
 D_2(T)=D(T)e^{-\operatorname{Tr}T}.
$$

**证明。** 先证明 $R$ 由 $\mathcal S_2$ 到 $\mathcal S_1$ 的连续性。假设 $\|T\|_2,\|S\|_2\le M$。对 $k\ge2$，
$$
 T^k-S^k=\sum_{j=0}^{k-1}T^j(T-S)S^{k-1-j}.
$$
每项包含 Hilbert–Schmidt 因子 $T-S$，且至少还有一个 $T$ 或 $S$ 的 Hilbert–Schmidt 因子与之相邻（其余因子由算子范数及理想不等式估计）。由第五十一章的平方类乘积界，每项迹范数不超过 $M^{k-1}\|T-S\|_2$。因此
$$
 \|R(T)-R(S)\|_1
 \le\|T-S\|_2\sum_{k\ge2}\frac{k(k-1)}{k!}M^{k-1},
$$
该级数收敛至有限常数（事实上等于 $M e^M$）。第五十二章的 Fredholm 行列式连续性于是给出 $D_2$ 的连续性。

在有限秩情形，取包含全部非零奇异值对应的左右奇异向量的有限维空间，有矩阵恒等式
$$
 \det((I+T)e^{-T})=\det(I+T)\,\det(e^{-T})
                =\det(I+T)e^{-\operatorname{Tr}T}.
$$
最后一步由有限矩阵三角化可验证：指数矩阵的对角元为原对角元的指数。若 $T$ 本身为迹类，取迹范数收敛的有限秩截断；它也在 Hilbert–Schmidt 范数下收敛，因为奇异值序列的平方和根不超过绝对和。利用两种行列式和迹的连续性，即得到一般的兼容式。

对任意 Hilbert–Schmidt 算子 $T$ 取 Hilbert–Schmidt 范数收敛的有限秩截断 $T_n$。每个 $D_2(zT_n)$ 由有限维式是整函数。由上述迹范数估计知 $R(zT_n)\to R(zT)$ 在任意有界的参数 $z$ 集合上一致；这些算子的迹范数有同一个上界。第五十二章中行列式外幂级数的尾项具有阶乘统一界，固定有限项则满足迹范数连续估计，所以 $D(R(zT_n))$ 在紧集上一致趋于 $D(R(zT))$。由全纯函数在紧集上一致收敛的极限定理得整性。

## 54.2 非零判据与乘法修正公式

**定理 54.2（二阶行列式的非零判据与乘法修正）。** 对任意 $T,S\in\mathcal S_2$，
$$
 D_2(T)\ne0\quad\Longleftrightarrow\quad I+T\text{ 有界可逆},
$$
且
$$
 D_2(T+S+TS)=D_2(T)D_2(S)\,e^{-\operatorname{Tr}(TS)} .
$$

**证明。** 首先 $I+R(T)=(I+T)e^{-T}$，其中 $e^{-T}$ 的有界逆为 $e^T$，这由指数幂级数的乘法公式可知。因此 $I+R(T)$ 可逆与 $I+T$ 可逆等价。由 $R(T)$ 为迹类和第五十二章的非零判据，得到第一式。

第二式在有限秩情况下由普通行列式的乘法性和上一节兼容式直接推出：普通行列式部分满足乘法性，而指数部分
$$
 e^{-\operatorname{Tr}(T+S+TS)}
       =e^{-\operatorname{Tr}T-\operatorname{Tr}S-\operatorname{Tr}(TS)}
$$
给出所求的修正因子。对一般 Hilbert–Schmidt 算子 $T,S$，二者未必属于迹类，所以不能使用上述迹的逐项分解；但 $TS$ 属于迹类，且 $T+S+TS$ 属于 Hilbert–Schmidt 类。取 Hilbert–Schmidt 范数收敛的有限秩逼近 $T_n,S_n$，有
$$
 \|T_nS_n-TS\|_1\le\|T_n-T\|_2\|S_n\|_2
                   +\|T\|_2\|S_n-S\|_2\longrightarrow0 .
$$
因此乘积项的迹收敛，乘积也在 Hilbert–Schmidt 范数下收敛，再用定理 54.1 的连续性即可在有限秩恒等式中取极限。因此最终公式只涉及有定义的 $\operatorname{Tr}(TS)$，不引入未定义的 $\operatorname{Tr}T$ 或 $\operatorname{Tr}S$。

## 54.3 局部解析表达与导数公式

**定理 54.3（局部解析表达）。** 对平方类 $T$，若 $\|T\|<1$，则
$$
 D_2(T)=\exp\left(
      \sum_{m=2}^\infty\frac{(-1)^{m+1}}m\operatorname{Tr}(T^m)\right).
$$
而对整函数 $d_2(z)=D_2(zT)$，在 $I+zT$ 可逆时有
$$
 d_2'(z)=-z\,d_2(z)\,
        \operatorname{Tr}\bigl((I+zT)^{-1}T^2\bigr).
$$

**证明。** 首式对有限秩 $T$ 是第五十二章对数级数消去与 $e^{-\operatorname{Tr}T}$ 对应的一阶项所得的结果。一般 Hilbert–Schmidt 算子 $T$ 的奇异值截断保持 $\|T_n\|\le\|T\|<1$，且 $\|T_n\|_2\le\|T\|_2$。对每个 $m\ge2$，上述幂差的迹范数估计给 $T_n^m\to T^m$ 在迹范数下成立，且
$$
 |\operatorname{Tr}(T_n^m)|\le\|T\|_2^2\|T\|^{m-2}.
$$
因此指数内的级数尾部由与 $n$ 无关的收敛几何级数控制，可逐项取极限；定理 54.1 的连续性即得第一式。

再对有限秩 $T$，由 $D_2(zT)=D(zT)e^{-z\operatorname{Tr}T}$ 和普通行列式导数公式可得
$$
\begin{aligned}
 (D_2(zT))'
 &=D_2(zT)\operatorname{Tr}\bigl((I+zT)^{-1}T-T\bigr)\\
 &=-z D_2(zT)\operatorname{Tr}\bigl((I+zT)^{-1}T^2\bigr).
\end{aligned}
$$
第二步用 $(I+zT)^{-1}-I=-z(I+zT)^{-1}T$。将迹内两项合并为包含二次迹类因子的表达式之后才能取 Hilbert–Schmidt 范数极限。具体地，固定 $z$ 使 $I+zT$ 可逆。在 $T_n\to T$ 的算子范数收敛下，对于足够大的 $n$，逆算子 $(I+zT_n)^{-1}$ 都存在并在算子范数下收敛到 $(I+zT)^{-1}$，此结论由 Neumann 级数推出。同时 $T_n^2\to T^2$ 于迹范数。由理想估计知右端迹项收敛。定理 54.1 的证明已经得到整函数 $D_2(zT_n)$ 在紧集上一致收敛，Cauchy 积分公式保证其导数在紧集上一致收敛。取极限就得到所求公式。

上述导数表达式包含迹类因子 $T^2$。即使 $T$ 不属于迹类，$T^2\in\mathcal S_1$，且 $(I+zT)^{-1}$ 在所讨论的可逆域内有界，因此乘积的迹有定义。

## 习题

<div data-mb-exercise="ch54-ex01">

**54.1　秩一算子的正规化行列式。** 若 $T=R_{x,y}$，求 $D_2(zT)$，并讨论内积 $\langle x,y\rangle=0$ 时的零点及可逆性。

</div>

<div data-mb-exercise="ch54-ex02">

**54.2　调和对角算子的正规化行列式。** 若 $T e_j=e_j/j$，用对角截断证明 $D_2(T)=e^{-\gamma}$，其中 $\gamma=\lim_{N\to\infty}(\sum_{j=1}^N j^{-1}-\log N)$。比较普通行列式截断。

</div>

<div data-mb-exercise="ch54-ex03">

**54.3　原点处的一阶与二阶导数。** 对一般平方类 $T$，令 $d_2(z)=D_2(zT)$，求 $d_2(0)$、$d_2'(0)$ 与 $d_2''(0)$。

</div>

<div data-mb-exercise="ch54-ex04">

**54.4　秩一投影的乘法修正因子。** 令 $T=tP$、$S=sP$，$P$ 为秩一正交投影，$t,s$ 任意复数。直接验证定理 54.2 的乘法公式，并取 $t=s=1$ 说明修正因子的必要性。

</div>

<div data-mb-exercise="ch54-ex05">

**54.5　自伴 Hilbert–Schmidt 扰动的行列式符号。** 若 $T=T^*$ 为平方类，且 $-1$ 不是本征值，证明 $D_2(T)$ 的符号由小于 $-1$ 的本征值（按重数）的个数 $m$ 的奇偶性决定，即符号为 $(-1)^m$。特别地，若 $I+T$ 正定可逆，则 $D_2(T)>0$。

</div>

[本章习题解答](SOLUTIONS.md#第五十四章)
