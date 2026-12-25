# 第一百五十五章 用平方根平衡法映射的 Newton 线性系统

当某个坐标将要贴住约束，投影斜率会变小，有时直接变成零。把 Newton 方程两边除以这个斜率，虽可把向量场和投影分开，却会放大近零坐标上的数值误差；斜率为零时更无从相除。其实不需要除法。把斜率的平方根放到向量场两侧，可以得到一个始终强单调的辅助系统。再用一个只含乘法的公式回到原步，零斜率既不用特殊填补，也不会破坏残差证书。

## 155.1 把强单调性变成可用的线性代数

设 $n\ge1$，$A\in\mathbb R^{n\times n}$ 满足 $(A+A^T)/2\succeq mI$、$\|A\|\le L$、$0<m\le L$。取 $a>0$，并令 $D$ 为实对称矩阵，$0\preceq D\preceq I$。$D$ 可以是[第148章](148_polyhedral_normal_map_newton_finite_termination.md)的片区斜率，也可以是[第154章](154_smoothing_newton_parameter_continuation.md)的光滑对角斜率。原 Newton 系统的矩阵为

$$
G=I-D+aAD=I+BD,\qquad B=aA-I .
$$

上一组章节给过 $G$ 的统一逆界，但 $G$ 未必强单调。取 $E=D^{1/2}$ 为半正定平方根；它由对称谱分解将特征值取非负平方根得到，唯一性来自任意半正定平方根与 $D$ 交换并在 $D$ 的各特征空间内只能取对应的非负标量。于是 $\|E\|\le1$、$E^2=D$。构造

$$
M=I+EBE=I-D+aEAE .
$$

**命题（平衡系统的统一下界）。** 令 $\gamma=\min(1,am)$、$\Lambda=\min(1+aL,1+\|B\|)$。对任意 $v\in\mathbb R^n$ 有 $v^TMv\ge\gamma\|v\|^2$、$\|M\|\le\Lambda$，从而 $M^{-1}$ 存在且 $\|M^{-1}\|\le\gamma^{-1}$，这些界不含 $D$ 的最小正特征值。

**证明。** 因 $\|Ev\|^2=v^TDv$，有

$$
v^TMv
=\|v\|^2-\|Ev\|^2+a(Ev)^TA(Ev)
\ge\|v\|^2+(am-1)\|Ev\|^2 .
$$

若 $am\ge1$，右边至少 $\|v\|^2$；若 $am<1$，从 $\|Ev\|^2\le\|v\|^2$ 且系数为负得下界 $am\|v\|^2$。对范数，$M=I-D+aEAE$ 给 $1+aL$，$M=I+EBE$ 给 $1+\|B\|$。最后 Cauchy–Schwarz 给 $\|Mv\|\ge\gamma\|v\|$，故有限维方阵满秩并有逆界。证毕。

当 $D$ 正定，形式上有 $M=EGE^{-1}$。然而如果 $D$ 逼近奇异，$\|E^{-1}\|$ 可以趋于无穷。这一相似变换能帮助发现公式，却不适合当成实现步骤。

## 155.2 即使斜率为零也不除以平方根

**定理（不使用逆平方根的恢复及残差关系）。** 对任意右端 $r\in\mathbb R^n$，若 $y$ 解 $My=Er$，则 $p=r-BEy$ 是 $Gp=r$ 的唯一解。当只算得 $\widetilde y$，以 $e=M\widetilde y-Er$ 记辅助系统残差、$\widetilde p=r-BE\widetilde y$ 记恢复步，则

$$
G\widetilde p-r=-BEe,\qquad
\|\widetilde p-p\|\le\frac{\|BE\|}{\gamma}\|e\|.
$$

**证明。** 精确解满足 $y+EBEy=Er$，所以 $E(r-BEy)=y$。对所构造的 $p$，有 $Gp=p+BE(Ep)=r$。若 $Gv=0$，左乘 $E$ 得 $M(Ev)=0$，由 $M$ 可逆知 $Ev=0$，再代 $v+BE(Ev)=0$ 得 $v=0$，故解唯一。

对近似解，$E\widetilde p=Er-EBE\widetilde y=\widetilde y-e$。代入 $G\widetilde p=\widetilde p+BE(E\widetilde p)$，正负的 $BE\widetilde y$ 抵消，得 $G\widetilde p-r=-BEe$。此外 $\widetilde p-p=-BE(\widetilde y-y)$，而 $\|\widetilde y-y\|\le\gamma^{-1}\|e\|$，故得到误差界。证毕。

若 $D$ 为对角矩阵，应用 $E$ 只需逐坐标乘平方根；若 $D$ 本身是正交投影，则 $E=D$。一般稠密的片区斜率凸组合不必具有这样廉价的平方根，因此应用成本需要单列评估。上面的结论只关乎在 $E$ 可用时，如何无除法地应用与恢复。原系统的内层精度仍应照着 $\|G\widetilde p-r\|$ 核对；只控制 $\|e\|$，需要乘上相应的传递常数。

## 155.3 奇异斜率下的完整计算

考虑 $n=2,a=1$、

$$
A=\begin{pmatrix}1&-4\\4&1\end{pmatrix},\qquad
D=\begin{pmatrix}1&0\\0&0\end{pmatrix}.
$$

$A$ 的对称部分是 $I$，故 $m=1$，$L=\sqrt{17}$ 可用。直接算得

$$
G=\begin{pmatrix}1&0\\4&1\end{pmatrix},\qquad M=I .
$$

$G$ 确实不单调：$v=(1,-1)^T$ 给 $Gv=(1,3)^T$、$v^TGv=-2$。但 $E=D$、$EBE=0$，所以平衡系统无需任何内迭代。取 $r=(2,-1)^T$，得 $y=Er=(2,0)^T$、$BEy=(0,8)^T$、$p=(2,-9)^T$，代回得到 $(2,8-9)^T=r$。被投影压成零的第二坐标仍会受第一坐标耦合，因此恢复不能只把辅助变量搬回去。

比如错误地近似取 $\widetilde y=(2,1)^T$，虽然辅助残差为 $(0,1)^T$，但是 $Ee=0$，恢复结果仍精确。在实际验收时，$\|BE\|\|e\|$ 只是从辅助求解误差推回去的一张充分证书；可廉价算 $BEe$ 时，直接用它更敏感。

## 习题

<div data-mb-exercise="ch155-ex01">

若 $D=0$、$D=I$ 或 $Er=0$，分别写出 $M,y,p$ 的化简公式。在 $Er=0$ 的情形，直接用原方程复核，不使用相似变换。

</div>

<div data-mb-exercise="ch155-ex02">

设 $A=\begin{pmatrix}1&-k\\k&1\end{pmatrix}$、$a=1$、$D=\operatorname{diag}(1,\varepsilon^2)$，$0<\varepsilon\le1,k\in\mathbb R$。算出 $G,M,E^{-1}$，以及 $M$ 的两个奇异值。说明 $\varepsilon\downarrow0$ 时，使用无除法恢复与显式逆平方根有何区别。

</div>

<div data-mb-exercise="ch155-ex03">

在仅知 $A$ 的对称部分下界及 $0\preceq D\preceq I$ 时，证明 $\gamma=\min(1,am)$ 不能普遍提高。另求 $M$ 对称部分的精确表达式，并说明若 $A$ 含有非零反对称部分，何时这一反对称部分仍可能在 $M$ 中消失。

</div>

<div data-mb-exercise="ch155-ex04">

若 $Er$ 不是零但很小，估计直接使用 $p_{\mathrm{trial}}=r$ 时，原线性系统的残差和与精确步 $p$ 的距离。要求两项估计都只使用 $\|Er\|$ 以及已知矩阵界。

</div>

<div data-mb-exercise="ch155-ex05">

若只得到平方根的近似 $\widetilde E$，假设 $0\preceq\widetilde E\preceq I$、$\|\widetilde E-E\|\le\epsilon$，并且对 $\widetilde D=\widetilde E^2$ 对应的系统精确恢复出 $\widetilde p$。证明它代回原方程的残差至多 $2\epsilon\|B\|K_a\|r\|$，其中 $K_a$ 是第148章的原 Newton 逆界。不要假设两个平方根相互交换。

</div>

[本章习题解答](SOLUTIONS.md#第一百五十五章)
