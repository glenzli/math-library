# 第二百三十四章　二值乘积噪声半群与尖锐的二至四范数超收缩

前面对 Bernoulli 交叉积的 Markov 半群使用了控制群位置与灯配置的适当墙长度。现在暂且只看底层二值概率函数代数，构造对各坐标独立翻转的噪声映射。这个映射在 Walsh 基上按有限集合的大小乘入指数系数，因此建立了另一种自然的生成算子即坐标计数算子。本章不仅验证在无限乘积上的正规保积分性、半群关系和谱隙，还使用单个二值坐标的精确四次矩计算，逐维张量化，证明一个具有最佳参数的二至四范数超收缩不等式。下一章将把此噪声延拓到整个群测度空间，并说明哪些性质会保留、哪些会失败。

## 234.1　二值独立翻转的噪声映射

设 $G$ 为非空可数离散群，$(X,\mu)=(\{0,1\}^{G},(\tfrac12,\tfrac12)^{\otimes G})$，令 $A=L^\infty(X,\mu)$。坐标按模二相加，记为 $x\oplus y$。对 $0\le\rho\le1$，取独立噪声配置 $y$ 的乘积概率 $\nu_\rho$，每坐标满足
$$
\nu_\rho(y_h=0)=\frac{1+\rho}{2},\qquad
\nu_\rho(y_h=1)=\frac{1-\rho}{2}.
$$

**定义 234.1（噪声映射）。** 对 $f\in A$，定义
$$
\mathsf T_\rho f(x)=\int_X f(x\oplus y)\,d\nu_\rho(y).
\tag{234.1}
$$

**命题 234.2（正规对称 Markov 映射）。** $\mathsf T_\rho$ 为 $A$ 上的正规含幺保积分完全正映射。对于 $f,g\in A$，有
$$
\langle g,\mathsf T_\rho f\rangle_{L^2(\mu)}
=\langle \mathsf T_\rho g,f\rangle_{L^2(\mu)} .
\tag{234.2}
$$
在 $\mu$ 下的几乎处处等价类上映射良定义。

**证明。** 对每个固定 $y$，$x\mapsto x\oplus y$ 保持二值均匀乘积概率：它在每个有限坐标集上置换均匀配置，故在生成的乘积 $\sigma$ 代数上保测。若 $f$ 与 $f'$ 仅在零测集不同，则对每个固定 $y$ 有 $f(x\oplus y)=f'(x\oplus y)$ 对几乎所有 $x$ 成立，由 Fubini 推得对几乎每个 $x$ 两个积分相同，所以映射在等价类上良定义（可先选 Borel 代表，完备化中的函数有几乎处处相同的 Borel 代表）。映射正线性且固定单位，交换积分并用上述保测性得到保积分。

对任意有限阶正函数矩阵 $[f_{ij}]$，在乘积 $(x,y)$ 上几乎处处有 $[f_{ij}(x\oplus y)]\ge0$，因此对几乎每个 $x$ 取 $y$ 的概率平均仍为正矩阵，这证明完全正性。对有限阶矩阵，正性可由可数个稠密复向量的二次型同时检验，故这里的几乎处处条件兼容。

再由 $x\mapsto x\oplus y$ 保测且自身为逆，
$$
\int_X\overline{g(x)} f(x\oplus y)\,d\mu(x)
=\int_X\overline{g(x\oplus y)} f(x)\,d\mu(x).
$$
对 $y$ 积分得 (234.2)。相同 Fubini 换元公式适用于任意 $g\in L^1(X,\mu)$ 和有界 $f$；$\mathsf T_\rho$ 在 $L^1$ 上良定义且由 Jensen 不等式为收缩。因此对于每个正规泛函 $f\mapsto\int g f$，复合 $\mathsf T_\rho$ 后仍对应某个 $L^1$ 函数（$\mathsf T_\rho g$）。这给出 $\mathsf T_\rho$ 的超弱连续性即正规性。证毕。

## 234.2　Walsh 基对角化、半群与谱隙

沿用第 216 章的 Walsh 基 $w_S(x)=\prod_{h\in S}(-1)^{x_h}$，其中 $S$ 为有限坐标集。

**命题 234.3（坐标计数半群）。** 对每个有限 $S$，
$$
\mathsf T_\rho w_S=\rho^{|S|} w_S,
\tag{234.3}
$$
其中约定空集的特征值为一，即使 $\rho=0$。并且
$$
\mathsf T_\rho\mathsf T_\sigma=\mathsf T_{\rho\sigma}
\quad(0\le\rho,\sigma\le1).
\tag{234.4}
$$
令 $\rho=e^{-t}$，则平方空间延拓形成强连续自伴收缩半群，其正生成算子为 $\mathsf Nw_S=|S|w_S$。

**证明。** $w_S(x\oplus y)=w_S(x)w_S(y)$，对噪声的独立坐标求期望，每个因子的均值为 $\nu_\rho(y_h=0)-\nu_\rho(y_h=1)=\rho$，故乘积为 $\rho^{|S|}$，得到 (234.3)。Walsh 函数为 $L^2(X,\mu)$ 的标准正交基；正、含幺、保积分映射由 Schwarz 不等式为平方收缩，且 (234.2) 自伴。所以在全平方空间中由该对角公式唯一决定映射，复合乘上两个特征值即为 $\rho\sigma$ 的特征值，给 (234.4)（再限制回有界代数）。当 $\rho=e^{-t}$，这些特征值为 $e^{-t|S|}$，由谱演算得正生成算子 $\mathsf N$，强连续性由平方可和系数和控制收敛得到。证毕。

特别地 $\mathsf T_0 f=(\int f\,d\mu)1$。对零均值函数，全部非空 $S$ 的基特征值至多为 $\rho$（$0\le\rho\le1$），而单坐标的特征值正为 $\rho$。若 $P_0$ 为标量平方投影，
$$
\|\mathsf T_\rho-P_0\|_{2\to2}=\rho .
\tag{234.5}
$$
因此该生成算子具有大小为一的谱隙，对应能量
$$
\mathcal E_{\mathsf N}(f)=\sum_S|S|\,|\langle w_S,f\rangle|^2
$$
满足 $\|f-\int f\|_2^2\le \mathcal E_{\mathsf N}(f)$（能量允许无穷），等号可在单坐标函数上取得。

## 234.3　单二值坐标的尖锐四次矩估计

先在二点均匀概率空间上，令 $\varepsilon=(-1)^x$ 为取 $\pm1$ 的均匀符号。任意复函数可写为 $f=a+b\varepsilon$（$a,b\in\mathbb C$），而 $\mathsf T_\rho f=a+\rho b\varepsilon$。

**引理 234.4（单坐标的二至四范数估计）。** 对 $0\le\rho\le1/\sqrt3$ 与任意 $a,b\in\mathbb C$，
$$
\|\mathsf T_\rho f\|_4\le\|f\|_2.
\tag{234.6}
$$
若 $\rho>1/\sqrt3$，则存在单坐标实函数违反 (234.6)。

**证明。** 先计算
$$
\begin{aligned}
\mathbb E|a+\rho b\varepsilon|^4
&=(|a|^2+\rho^2|b|^2)^2
+4\rho^2(\operatorname{Re}(\overline a b))^2\\
&\le |a|^4+6\rho^2|a|^2|b|^2+\rho^4|b|^4.
\end{aligned}
$$
当 $\rho^2\le1/3$ 时，$6\rho^2\le2$ 且 $\rho^4\le1$，故右边不超过 $(|a|^2+|b|^2)^2=\|f\|_2^4$，取四次方根得 (234.6)。

若 $\rho>1/\sqrt3$，取实 $a=1,b=s$，其中 $s>0$ 待选。此时上述四次矩不等式实际为等式，且四次范数与二次范数的四次幂之差为
$$
(6\rho^2-2)s^2+(\rho^4-1)s^4.
$$
一次 $s^2$ 系数严格正。取 $s$ 足够小，使 $s^4$ 项即便非正，也不抵消该正二次项（若 $\rho=1$ 则四次项为零），得到严格正差，故违反 (234.6)。证毕。

这里不等式对复值函数同样成立，参数最优性的反例却只需实值小扰动。

## 234.4　从单坐标张量化到任意乘积

**定理 234.5（二至四范数超收缩的尖锐参数）。** 对任意非空可数坐标集 $G$ 和二值均匀乘积概率，噪声映射 $\mathsf T_\rho$ 满足
$$
\|\mathsf T_\rho f\|_4\le\|f\|_2\qquad(f\in L^2(X,\mu))
\tag{234.7}
$$
当且仅当 $0\le\rho\le1/\sqrt3$。这里左边使用平方空间延拓；当不等式成立时其像属于 $L^4$。

**证明。** 充分性先从有限坐标数 $n$ 归纳。单坐标由引理 234.4。假设前 $n-1$ 坐标已经有该结论，在最后一个符号坐标 $\varepsilon$ 下，把函数写为 $f(x,\varepsilon)=a(x)+b(x)\varepsilon$。设 $S_\rho$ 为作用于前 $n-1$ 坐标的噪声，由噪声独立性，
$$
\mathsf T_\rho f(x,\varepsilon)=S_\rho a(x)+\rho S_\rho b(x)\varepsilon .
$$
对每个固定 $x$，单坐标估计给
$$
\mathbb E_\varepsilon|\mathsf T_\rho f(x,\varepsilon)|^4
\le (|S_\rho a(x)|^2+|S_\rho b(x)|^2)^2.
$$
再对 $x$ 积分并取平方根，由 $L^2$ 三角不等式和归纳假设，
$$
\begin{aligned}
\|\mathsf T_\rho f\|_4^2
&\le\big\||S_\rho a|^2+|S_\rho b|^2\big\|_2\\
&\le\|S_\rho a\|_4^2+\|S_\rho b\|_4^2\\
&\le\|a\|_2^2+\|b\|_2^2=\|f\|_2^2 .
\end{aligned}
$$
最后等号用最后一个符号均值零、平方为一，故对两个函数部分交叉项积分为零。取平方根得 (234.7) 对 $n$ 坐标成立，完成归纳。

若 $G$ 可数无限，有限坐标函数在 $L^2$ 中稠密（命题 216.1）。对任意 $f$ 取有限坐标函数 $f_j\to f$ 于 $L^2$。两个有限坐标函数的差仍为有限坐标函数，故 (234.7) 对 $f_j-f_k$ 成立，从而 $\mathsf T_\rho f_j$ 在 $L^4$ 中 Cauchy，收敛到某个 $g\in L^4$。概率空间上 $L^4$ 范数控制 $L^2$ 范数，故此收敛也在 $L^2$ 成立；而 $\mathsf T_\rho$ 为平方收缩，其 $L^2$ 像必趋于 $\mathsf T_\rho f$。极限唯一给 $g=\mathsf T_\rho f$，再让 $j\to\infty$ 得 (234.7)。有限 $G$ 已由归纳证明。

必要性：因 $G$ 非空，可选择任一坐标，用只依赖该坐标的实反例函数。它的原范数及噪声后的范数与单二值空间完全相同，故由引理 234.4 得参数不能超过 $1/\sqrt3$。证毕。

以时间记号 $\rho=e^{-t}$ 表示，尖锐二至四超收缩发生在 $t\ge\tfrac12\log3$。它比平方空间自伴收缩更强，因为目标范数的指数从二升到四，不能从一般的完全正性自动得到。

## 习题

[查看本章题解](SOLUTIONS.md#第二百三十四章)

<div data-mb-exercise="ch234-ex01">

**练习 234.1（Walsh 噪声的特征值）。** 取 $\rho=1/2$，设两个有限集合 $S,R$ 的大小分别为二、四，求 $\mathsf T_\rho(3w_S-2w_R)$。若 $S\ne R$，计算其平方范数平方。

</div>

<div data-mb-exercise="ch234-ex02">

**练习 234.2（单坐标精确四次矩）。** 在单个二值坐标中，取 $f=2+\varepsilon$、$\rho=1/2$，求 $\|\mathsf T_\rho f\|_4^4$ 与 $\|f\|_2^4$。

</div>

<div data-mb-exercise="ch234-ex03">

**练习 234.3（超收缩阈值的反例）。** 取 $\rho=1$、$f=1+\tfrac12\varepsilon$，直接计算两范数的四次幂并验证二至四收缩失败。

</div>

<div data-mb-exercise="ch234-ex04">

**练习 234.4（两坐标张量积）。** 对两个不同坐标 $h,k$，令 $f=(1+w_{\{h\}})(1+w_{\{k\}})$。展开其 Walsh 系数，求 $\mathsf T_\rho f$ 及原函数的平方范数。

</div>

<div data-mb-exercise="ch234-ex05">

**练习 234.5（计数生成算子的谱隙）。** 取 $f=2\,1+3w_{\{h\}}+w_{\{h,k\}}$，其中 $h\ne k$。计算 $\mathcal E_{\mathsf N}(f)$ 与到标量部分的平方距离，验证 Poincaré 估计。

</div>
