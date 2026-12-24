# 第七十五章　素数实圆分单位的对数行列式：有限群 Fourier 变换刻画调节子

Dirichlet 单位定理告诉我们完全实的 $h$ 次数域具有 $h-1$ 个独立的基本单位，但并没有告诉我们这些单位的具体形式。在素数圆分域的最大实子域中，存在一组由单位根之差的比值显式给出的候选单位。它们的嵌入值形成一个有限阿贝尔群上的平移矩阵，因而可用特征标对角化，直接计算单位对数行列式。本章先完成这一纯代数与有限 Fourier 的计算，再与 Dirichlet L 值建立联系；下一章将利用解析类数公式证明这些单位确实独立，并精确确定它们生成的子群指数。

## 75.1 从单位根之差得到真正的实单位

设 $p$ 为奇素数，$\zeta=e^{2\pi i/p}$，$L=\mathbb Q(\zeta)$，$F=\mathbb Q(\zeta+\zeta^{-1})$ 为最大实子域。记
$$
 G=U(p)/\{\pm1\},\qquad h=|G|=(p-1)/2 .
$$
由第六十四章，$F$ 为完全实 $h$ 次数域，Galois 群为 $G$，其整数环为 $\mathbb Z[\zeta+\zeta^{-1}]$。任取 $a\in\{1,\ldots,p-1\}$ 且 $p\nmid a$，定义
$$
 v_a=\frac{1-\zeta^a}{1-\zeta}
     =1+\zeta+\cdots+\zeta^{a-1}\in\mathcal O_L .
$$
$\zeta^a$ 也是本原 $p$ 次单位根，所以 $1-\zeta^a$ 和 $1-\zeta$ 具有相同域范数（存在圆分自同构将它们相互映射）；因此 $\operatorname{Norm}_{L/\mathbb Q}(v_a)=1$。由代数整数单位的范数判据，$v_a$ 为 $L$ 中的单位。

现在对 $G$ 的每个陪集选择其在 $1,\ldots,p-1$ 中唯一的奇数代表 $a$（因为 $a$ 与 $p-a$ 一奇一偶）。将单位乘以一个单位根，置
$$
 \epsilon_a=\zeta^{(1-a)/2}\frac{1-\zeta^a}{1-\zeta}.
 \tag{75.1}
$$
因 $a$ 已选为奇数，指数 $(1-a)/2$ 是整数。直接取复共轭，
$$
 \overline{v_a}
 =\frac{1-\zeta^{-a}}{1-\zeta^{-1}}
 =\zeta^{1-a}v_a,
$$
故
$$
 \overline{\epsilon_a}=\zeta^{(a-1)/2}\zeta^{1-a}v_a
                      =\epsilon_a .
$$
所以 $\epsilon_a\in F$，且它和它的逆都是 $L$ 中的代数整数并落在 $F$ 中，故 $\epsilon_a\in\mathcal O_F^\times$。对于恒等陪集，用代表 $a=1$，有 $\epsilon_1=1$。其他 $h-1$ 个陪集给出一组具体的实圆分单位。

其在选定嵌入中还可以写成
$$
 \epsilon_a=\frac{\sin(\pi a/p)}{\sin(\pi/p)} .
 \tag{75.2}
$$
因为 $1-\zeta^a=-2i e^{\pi ia/p}\sin(\pi a/p)$，分式的复相位恰由 (75.1) 中的单位根抵消。不过在其他嵌入中 $\epsilon_a$ 可能变号，故对数调节子必须使用绝对值。若 $\sigma_b$ 对应 $b\in G$，则单位根因子绝对值为一，
$$
 \log|\sigma_b(\epsilon_a)|
 =\log|1-\zeta^{ab}|-\log|1-\zeta^b|.
 \tag{75.3}
$$
右边与正负代表选择无关，因为 $\zeta^{-c}=\overline{\zeta^c}$ 导致 $|1-\zeta^c|=|1-\zeta^{-c}|$。

## 75.2 对数矩阵的有限 Fourier 行列式

令 $g(b)=\log|1-\zeta^b|$，将它视为 $G$ 上的实值函数。由于 $F$ 完全实，单位对数均使用权重一。按 (75.3)，所有非恒等陪集单位构成的对数列向量是
$$
 (\ell(\epsilon_a))_b=g(ba)-g(b),\qquad a\ne1,\ b\in G.
$$
列和都为零，因为乘 $a$ 置换了整个有限群。

令 $R_{\mathrm{cyc}}$ 为这个 $h\times(h-1)$ 矩阵删去任一行后的行列式绝对值（若 $h=1$，空行列式为一）。此时我们尚未证明矩阵满秩，因此暂时只称它为单位候选的对数行列式；如果它非零，才可将其解释成圆分单位子格的调节子。

**引理。** 对任意有限阿贝尔群 $G$ 及函数 $g:G\to\mathbb C$，有
$$
 \boxed{R_{\mathrm{cyc}}
 =\prod_{\substack{\chi\in\widehat G\\\chi\ne1}}
   \left|\sum_{b\in G}\chi(b)g(b)\right|,}
 \tag{75.4}
$$
其中左边仍以同样差列矩阵及删除一行定义。

**证明。** 在列向量空间 $\mathbb C^G$ 中，令
$$
 W=\{x:\sum_{b\in G}x_b=0\},
 \qquad
 M_{b,a}=g(ba^{-1}).
$$
$M$ 每列的和都是常数 $\sum_b g(b)$，所以 $M$ 保持 $W$。取 $W$ 的基 $e_a-e_1$（$a\ne1$），其在非恒等坐标上的分量正好是基展开系数。于是 $M|_W$ 在该基下的矩阵就是删除恒等行后的差列矩阵 $(g(ba^{-1})-g(b))_{b,a\ne1}$。把其列按 $a\mapsto a^{-1}$ 重排，恰得到原来的候选单位对数矩阵删行，因此行列式绝对值相同。

另一方面，对每个特征标 $\chi$，定义向量 $v_\chi=(\chi(a))_{a\in G}$。则
$$
 (Mv_\chi)_b=\sum_a g(ba^{-1})\chi(a)
 =\chi(b)\sum_c g(c)\overline{\chi(c)},
$$
其中代换 $c=ba^{-1}$，且单位根值满足 $\chi(c)^{-1}=\overline{\chi(c)}$。所以它们都是特征向量。

这些向量构成一组基：两个不同特征标的商是非平凡特征标，其全群上的和为零（选一个特征值不为一的群元素乘换求和，即可证明）；而每个特征标值的绝对值为一，故各向量相互正交且非零。由第五十九章的特征标计数，它们个数为 $|G|$，所以确成基。其中平凡特征标对应常向量，全部非平凡特征标的向量和为零且构成 $W$ 的一组基。于是
$$
 \det(M|_W)=
 \prod_{\chi\ne1}\sum_{b\in G}\overline{\chi(b)}g(b).
$$
取绝对值，并利用特征标集合在共轭下封闭，便得到 (75.4)。删去任意其他行时，仅改变行列式的符号，因为各列和为零；所以引理也适用于任意删行选择。证毕。

该恒等式以实际单位嵌入对数构造矩阵，但行列式的计算完全化成各个一维特征标下的 Fourier 系数。下一节求出这些系数对应的 L 值。

## 75.3 偶特征标的 Gauss 和与一阶 L 值

将 $G=U(p)/\{\pm1\}$ 的特征标提升为模 $p$ 的偶特征标，仍记为 $\chi$，满足 $\chi(-1)=1$。若它非平凡，则其导子恰是素数 $p$，所以已经是原始特征标。令
$$
 \tau(\chi)=\sum_{a=1}^{p-1}\chi(a)\zeta^a .
$$
对整数 $k$，直接换元给出
$$
 T_\chi(k):=\sum_{a=1}^{p-1}\chi(a)\zeta^{ak}
 =\begin{cases}
   \overline{\chi(k)}\tau(\chi),&p\nmid k,\\
   0,&p\mid k .
  \end{cases}
 \tag{75.5}
$$
第一种情况因 $a\mapsto ak\bmod p$ 为置换；第二种情况因非平凡特征标在全单位群上的和为零。这里把 $\chi$ 按原始模 $p$ 延伸到整数函数，所以两种情况也可合写为 $T_\chi(k)=\overline{\chi(k)}\tau(\chi)$。

由有限加法 Fourier 正交性，
$$
 \sum_{k=0}^{p-1}|T_\chi(k)|^2
 =p\sum_{a=1}^{p-1}|\chi(a)|^2=p(p-1).
$$
确实展开左边并将 $k$ 的和提前，内部 $\sum_{k=0}^{p-1}\zeta^{(a-b)k}$ 在 $a=b$ 时为 $p$，否则为零。再由 (75.5)，左边恰为 $(p-1)|\tau(\chi)|^2$，所以
$$
 |\tau(\chi)|=\sqrt p .
 \tag{75.6}
$$

现在定义非平凡特征标的一阶 Dirichlet L 值
$$
 L(1,\chi)=\sum_{k=1}^\infty\frac{\chi(k)}k .
$$
该级数虽未必绝对收敛，却一定收敛：特征标的一个完整模 $p$ 周期内和为零，因此所有部分和均有统一界，Dirichlet 判据适用。更进一步，对实数 $u\ge1$，部分求和给出从 $M$ 开始的尾和绝对值一致为 $O(1/M)$（因为 $k^{-u}$ 单调趋零且首项不超过 $M^{-1}$）。所以其在 $u=1$ 处的值也等于绝对收敛半平面中的实轴右侧极限 $\lim_{u\downarrow1}L(u,\chi)$。

对 $0<r<1$，由幂级数恒等式
$$
 \log|1-r\zeta^a|
   =-\sum_{k=1}^\infty\frac{r^k\cos(2\pi ak/p)}k.
$$
将其乘以 $\chi(a)$ 并对 $a=1,\ldots,p-1$ 求和，交换有限和与绝对收敛级数。因 $\chi(-1)=1$，余弦的两个指数和相同（$T_\chi(-k)=T_\chi(k)$），故由 (75.5)
$$
 \sum_{a=1}^{p-1}\chi(a)\log|1-r\zeta^a|
 =-\tau(\chi)\sum_{k=1}^\infty\frac{r^k\overline{\chi(k)}}k .
 \tag{75.7}
$$
令 $r\uparrow1$。左边有限和自然连续趋于 $\sum_a\chi(a)g(a)$，因为本原根 $\zeta^a$ 均不等于一。右边的加权级数趋于未加权的收敛级数：这是 Abel 极限定理，在此也可直接由部分和证明，若 $S_n=\sum_{k=1}^n\bar\chi(k)/k\to S$，则 $\sum_{k\ge1} r^k\bar\chi(k)/k=(1-r)\sum_{n\ge1}r^n S_n$；有限初段在 $r\uparrow1$ 时趋零，远端替换 $S_n$ 为 $S$ 的误差可任意小，剩余几何和趋于 $S$。

又因 $g$ 与 $\chi$ 都不变于正负代表替换，全单位群求和恰为 $G$ 求和的两倍。因此
$$
 \boxed{\sum_{b\in G}\chi(b)g(b)
       =-\frac12\tau(\chi)L(1,\bar\chi),\qquad
       \chi\ne1.}
 \tag{75.8}
$$
这一推导不需要先知晓 $L(1,\chi)$ 非零；它只是对 Fourier 系数的一个精确表达。

## 75.4 候选单位对数行列式的 L 值乘积

将 (75.8) 列入 (75.4)，再用 (75.6) 及特征标共轭配对，即得
$$
 \boxed{R_{\mathrm{cyc}}=
 \left(\frac{\sqrt p}{2}\right)^{h-1}
    \left|\prod_{\substack{\chi\in\widehat{U(p)}\\
                       \chi(-1)=1,\ \chi\ne1}} L(1,\chi)\right|.}
 \tag{75.9}
$$
这个式子已经非常接近类数公式：右侧恰含最大实圆分子域除主特征标外的全部 L 因子。我们尚未证明它非零；也没有声明这些单位在完整单位群中的指数。下一章正是通过前面已经证明的解析类数公式完成这两步，从而不必额外引用非消失定理或预设圆分单位独立。

当 $p=5$ 时 $G$ 阶二，唯一非平凡偶特征标在身份陪集取一、另一陪集取负一。可选奇数代表 $a=3$，由 (75.2)，$\epsilon_3=\sin(3\pi/5)/\sin(\pi/5)=2\cos(\pi/5)$。候选单位的对数矩阵删行绝对值是 $\log\epsilon_3$。公式 (75.9) 则将它表达为 $\sqrt5/2$ 乘模五非平凡二次 L 值的绝对值。下一章将验证这个候选单位实际上生成实二次域的整个自由单位部分。

## 习题

<div data-mb-exercise="ch75-ex01">

当 $p=7$ 时，列出 $G$ 的三个奇数代表，写出两个非恒等陪集对应的单位 $\epsilon_a$，并说明为什么其绝对值在不同实嵌入下由正弦比值给出。

</div>

<div data-mb-exercise="ch75-ex02">

取一个三阶循环群 $G=\{1,b,b^2\}$，设 $g(1)=A,g(b)=B,g(b^2)=C$。写出差列矩阵删除恒等行后的 $2\times2$ 行列式，并与两个非平凡特征标 Fourier 系数的乘积比较。

</div>

<div data-mb-exercise="ch75-ex03">

对非平凡模素数 $p$ 特征标 $\chi$，由加法 Fourier 正交性证明 $\sum_{k=0}^{p-1}|T_\chi(k)|^2=p(p-1)$，进而说明为什么 Gauss 和不为零。

</div>

<div data-mb-exercise="ch75-ex04">

在 (75.7) 中，解释偶性 $\chi(-1)=1$ 的作用。若 $\chi$ 为奇特征标，则 $\sum_{a=1}^{p-1}\chi(a)g(a)$ 等于什么？为什么这样的对数系数不能用于完全实子域的单位调节子公式？

</div>

<div data-mb-exercise="ch75-ex05">

证明模素数 $p$ 的非平凡特征标的整数函数部分和有界，并说明 $L(u,\chi)$ 实数 $u\downarrow1$ 的极限等于条件收敛级数 $L(1,\chi)$。

</div>
