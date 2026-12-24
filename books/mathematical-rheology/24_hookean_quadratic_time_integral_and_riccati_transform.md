# 第二十四章　Hookean 构象平方时间积分的有限窗指数矩

第二十三章已经算出平衡构象的时间平均方差。这能回答平均读数通常会有多大波动，却不能直接区分短窗内罕见的大偏差。对线性 Hookean 弹簧，平方构象的时间积分有比方差更完整的描述：它的指数矩可以通过一个标量 Riccati 方程精确求出。这里先把时间归一化为连接向量的松弛时间，再分别处理给定初态与随机平衡初态，使两种实验条件不会混在同一公式里。

## 24.1 无量纲过程与指数矩

将第二十三章的物理时间记为 $t$，令 $s=t/(2\tau)$。一维无流平衡连接向量在新时间下满足

$$
dX_s=-X_s\,ds+\sqrt2\,dW_s.
$$

布朗运动已按新时间重新标度；其生成元为 $L=\partial_{xx}-x\partial_x$。给定时长 $T\ge0$，定义

$$
J_T=\int_0^T X_s^2\,ds,\qquad
u_q(T,x)=\mathbb E_x e^{qJ_T}.
$$

$\mathbb E_x$ 表示 $X_0=x$ 的条件实验，参数 $q$ 是平方积分的变换参数，并非流动速度。$q<0$ 抑制大构象轨道，$q>0$ 放大它们。为得到统一的实数公式，本章始终取 $q<1/4$；这不是声称所有有限窗的指数矩到 $1/4$ 就发散。令

$$
\delta=\sqrt{1-4q}>0.
$$

**定理 24.1（给定初态的有限窗指数矩）。** 对任意 $x\in\mathbb R$、$q<1/4$ 与 $T\ge0$，有

$$
\begin{aligned}
u_q(T,x)&=\exp\left(b_q(T)+\frac12a_q(T)x^2\right),\\
a_q(T)&=\frac{2q\sinh(\delta T)}{\delta\cosh(\delta T)+\sinh(\delta T)},\\
b_q(T)&=\frac T2-\frac12\log\left(\cosh(\delta T)+\frac{\sinh(\delta T)}{\delta}\right).
\end{aligned}
$$

**证明。** 先建立一个候选函数 $v(T,x)=e^{b(T)+a(T)x^2/2}$。代入演化方程 $\partial_Tv=Lv+qx^2v$ 及初值 $v(0,x)=1$，比较常数和 $x^2$ 系数，得到

$$
a'=2a^2-2a+2q,\qquad b'=a,\qquad a(0)=b(0)=0.
$$

令 $y=e^{-2b}$，则 $a=-y'/(2y)$，从而

$$
y''+2y'+4qy=0,\qquad y(0)=1,\quad y'(0)=0.
$$

直接解常系数微分方程：

$$
y(T)=e^{-T}\left(\cosh(\delta T)+\frac{\sinh(\delta T)}{\delta}\right).
$$

括号严格为正，故 $a,b$ 在所有非负时间上有定义，且代回给出定理中的公式。

还需证明所得演化解确为所求期望，而不能仅凭形式代入就认定无界势的概率公式成立。对固定终点 $T$，使用 Itô 公式于

$$
M_s^{(q)}=e^{q\int_0^s X_r^2\,dr}\,v(T-s,X_s),
\qquad 0\le s\le T.
$$

由于候选函数满足演化方程，全部漂移项相消，剩余项为 $\sqrt2 M_s^{(q)}a_q(T-s)X_s\,dW_s$；故 $M^{(q)}$ 是连续非负局部鞅。取使过程停止在有界区间内的局部化停时，停止后的随机积分在有限窗平方可积，因而其期望等于初值。

当 $q\le0$ 时，显式公式给出 $a_q\le0$，再由 $b_q'=a_q$ 得 $b_q\le0$。因此 $0<M_s^{(q)}\le1$，停止后的期望可用支配收敛传到 $s=T$。

若 $0<q<1/4$，选 $p>1$ 使 $pq<1/4$。可比较两个 Riccati 解 $a_{pq}$ 与 $p a_q$：差 $w=a_{pq}-p a_q$ 满足

$$
w'=[2(a_{pq}+pa_q)-2]w+2p(p-1)a_q^2,\qquad w(0)=0.
$$

该线性方程的变常数式显示 $w\ge0$，从而 $b_{pq}\ge p b_q$。于是逐轨道有

$$
(M_s^{(q)})^p\le M_s^{(pq)}.
$$

非负局部鞅 $M^{(pq)}$ 是超鞅（可由停止后的鞅等式结合条件 Fatou 引理得到），故对不超过 $T$ 的任意停时，右端期望不超过 $v_{pq}(T,x)$。这给 $q$ 的停止局部鞅一个一致的 $L^p$ 上界，因而一致可积。局部化停时趋向窗终点时，路径连续及一致可积保证期望收敛，于是

$$
v(T,x)=\mathbb E_x M_T^{(q)}=\mathbb E_x e^{qJ_T}.
$$

此处终端候选函数为 $v(0,\cdot)=1$。结合 $q\le0$ 的处理，结论覆盖全部指定参数。$\square$

## 24.2 平衡初态的高斯积分

在平衡实验中，$X_0$ 是与以后布朗增量独立的标准高斯。因随机初态也会使平方平均产生波动，不能只把上一公式中的 $x^2$ 换为其均值一。

**定理 24.2（平衡有限窗变换）。** 对上述平衡初态，

$$
Z_T(q):=\mathbb E e^{qJ_T}
=\frac{e^{T/2}}{\sqrt{\cosh(\delta T)+
      \frac{1-2q}{\delta}\sinh(\delta T)}} ,
\qquad q<\frac14.
$$

**证明。** 当 $q\le0$，有 $a_q\le0<1$；当 $0<q<1/4$，因为 $\cosh(\delta T)\ge\sinh(\delta T)\ge0$，

$$
0\le a_q(T)\le\frac{2q}{1+\delta}=\frac{1-\delta}{2}<1.
$$

故标准高斯积分合法，给出 $\mathbb E \exp(a_q X_0^2/2)=(1-a_q)^{-1/2}$。将 $e^{b_q}(1-a_q)^{-1/2}$ 代入显式式子并合并同一根号下的两项，即得 $Z_T(q)$。$\square$

在 $q=0$，$\delta=1$，分母中的双曲函数和等于 $e^T$，所以 $Z_T(0)=1$。在任何 $q_0<1/4$ 的邻域取更大的变换参数仍小于 $1/4$，利用 $J_T\ge0$，即可为 $J_T^k e^{qJ_T}$ 找到可积指数上界。这保证关于 $q$ 的有限阶求导都能移入期望；例如 $\partial_q \log Z_T(0)$ 与 $\partial_q^2\log Z_T(0)$ 正是均值及方差。

根据上一章的两时协方差，在新的时间单位下

$$
\mathbb E J_T=T,\qquad
\operatorname{Var}(J_T)=2T-(1-e^{-2T}).
$$

这是理解变换式局部行为的一次核对：长窗的积分方差约为 $2T$，而不是与路径记录密度成正比。

## 24.3 各构象分量与对称二次型

对独立的标准 $d$ 维平衡 OU 过程 $X_s$，矩阵读数 $Q$ 取任意实对称矩阵，定义

$$
J_T(Q)=\int_0^T X_s^{\mathsf T}QX_s\,ds.
$$

设 $Q$ 的全部实特征值为 $\lambda_1,\ldots,\lambda_d$。正交变换使初态仍标准高斯、驱动仍为标准布朗，因而转到特征基后，各坐标过程相互独立。对满足每个 $q\lambda_j<1/4$ 的实参数 $q$，

$$
\mathbb E e^{qJ_T(Q)}=\prod_{j=1}^d Z_T(q\lambda_j).
$$

特别地，$Q=I_d$ 时右端为 $Z_T(q)^d$。若 $Q$ 不定，$J_T(Q)$ 可取正负值，但只要每个特征方向满足上述参数限制，乘积依然有效。

物理时长 $H$ 对应归一时长 $T=H/(2\tau)$。若以物理时间直接积分，则 $\int_0^H R_t^2dt=2\tau J_T$。因此其变换参数需相应乘 $2\tau$，而时间平均 $\frac1H\int_0^H R_t^2dt=J_T/T$ 不受单位变更影响。下一章将利用这个平均的指数矩计算长记录中超过给定构象水平的概率指数。

## 习题

<div data-mb-exercise="ch24-ex01">

取平衡一维过程、$q=-2$、$T=\log2$。不使用数值近似，计算 $Z_T(q)$。

</div>

<div data-mb-exercise="ch24-ex02">

对确定初态 $X_0=x$，从显式 OU 解的条件二阶矩计算 $\mathbb E_x J_T$。何时它恰为 $T$？

</div>

<div data-mb-exercise="ch24-ex03">

平衡一维过程中，利用 $\operatorname{Cov}(X_s^2,X_t^2)=2e^{-2|t-s|}$ 直接计算 $\operatorname{Var}(J_T)$，并求其短窗和长窗的首项。

</div>

<div data-mb-exercise="ch24-ex04">

二维修正读数 $Q=\operatorname{diag}(2,-1)$。求上面乘积公式所保证的 $q$ 的区间及指数矩，比较它与只看正方向的情形。

</div>

<div data-mb-exercise="ch24-ex05">

交换回物理时间 $\tau=2$、实验时长 $H=8$。平衡一维构象积分的参数取 $\eta=-1/2$。用归一化公式精确表达 $\mathbb E\exp(\eta\int_0^H R_t^2dt)$。

</div>

[查看习题解答](SOLUTIONS.md#第二十四章)
