# 第二十二章　矩阵平方根怎样随输入变化，接近零时又会怎样

对关系 $S^2=A$ 求一阶变分，其线性项为 $SX+XS$；一般情况下 $X$ 与原矩阵不对易，不能简化为 $2SX$。本章以正定左右系数的 Sylvester 方程为工具，证明正定矩阵平方根及逆平方根的扰动界、导数和二次余项估计，并研究半正定范围内的平方根序单调性与全局 Hölder 连续性。

## 22.1　两侧的正谱把 Sylvester 方程锁定

**引理 22.1（正定左右系数）。** 设 $S,T$ 是同阶正定 Hermitian 矩阵，最小特征值分别为 $s,t>0$。对任意同阶矩阵 $E$，方程 $SX+XT=E$ 有唯一解
$$
X=\int_0^\infty e^{-uS}E e^{-uT}\,du ,
\qquad
\|X\|_{\rm op}\le \frac{\|E\|_{\rm op}}{s+t}.
\tag{22.1}
$$
同样的界也对 Frobenius 范数成立。

**证明。** 分别以 $S$ 的谱投影左乘、$T$ 的谱投影右乘，方程中每个未知谱块的系数为对应特征值之和，且和至少为 $s+t$，因此方程有唯一解。为验证积分表示，对被积矩阵求导：
$$
-\frac{d}{du}(e^{-uS}E e^{-uT})=S e^{-uS}E e^{-uT}+ e^{-uS}E e^{-uT}T .
$$
被积矩阵在零处的值是 $E$，无穷远处趋零，因为 $\|e^{-uS}\|_{\rm op}=e^{-us}$、$\|e^{-uT}\|_{\rm op}=e^{-ut}$。积分得到方程。在上述两种范数下，被积矩阵的范数至多 $e^{-u(s+t)}\|E\|$；对 Frobenius 范数使用左右乘以有界矩阵的范数界即可。积分得估计。

## 22.2　平方根不是只有一阶近似，还有可核对的余量

**定理 22.2（正定平方根的扰动）。** 设 $A,B$ 正定，$S=A^{1/2},T=B^{1/2}$，最小特征值记为 $s=\lambda_{\min}(S)$、$t=\lambda_{\min}(T)$。则
$$
\|S-T\|_{\rm op}\le \frac{\|A-B\|_{\rm op}}{s+t},\qquad
\|S^{-1}-T^{-1}\|_{\rm op}\le\frac{\|A-B\|_{\rm op}}{st(s+t)}.
\tag{22.2}
$$
令 $B=A+E$，$X$ 解 $SX+XS=E$。则
$$
\|T-S-X\|_{\rm op}\le\frac{\|E\|_{\rm op}^2}{2s(s+t)^2}.
\tag{22.3}
$$
因此平方根在正定矩阵上的导数是 $E\mapsto X$；逆平方根的导数为 $E\mapsto-S^{-1}XS^{-1}$。

**证明。** 记 $D=S-T$，有 $SD+DT=S(S-T)+(S-T)T=S^2-T^2=A-B$，含左右异项的乘积相消，故 (22.1) 给第一条；结合 $S^{-1}-T^{-1}=S^{-1}(T-S)T^{-1}$ 得第二条。为估计余项，记 $Z=T-S$；从 $(S+Z)^2=S^2+E$ 有 $SZ+ZS=E-Z^2$。减去 $SX+XS=E$ 后，应用 (22.1) 的同系数情形和上面的差值界，得
$$
\|Z-X\|_{\rm op}\le\frac{\|Z^2\|_{\rm op}}{2s}\le\frac{\|E\|_{\rm op}^2}{2s(s+t)^2}.
$$
故该余项具有二次阶估计。逆平方根由逆矩阵恒等式：$T^{-1}-S^{-1}=-S^{-1}ZT^{-1}$。减去 $-S^{-1}XS^{-1}$，一项含 $Z-X$，另一项含 $Z$ 与 $T^{-1}-S^{-1}$ 的乘积；当 $\|E\|$ 足够小时，$A+E\succeq(\lambda_{\min}(A)-\|E\|_{\rm op})I$ 给 $t$ 的统一正下界，所以两项都是 $O(\|E\|^2)$。这也给出了导数公式。与[上一章](21_matrix_function_derivatives_and_divided_differences.md)核对时，原矩阵特征值 $\lambda,\mu>0$ 的平方根差商是 $1/(\sqrt\lambda+\sqrt\mu)$，就是 Sylvester 方程块上的系数。

## 22.3　到了零谱，线性稳定性换成半阶界

对 Hermitian 矩阵，用 $A\preceq B$ 表示 $B-A$ 半正定。平方根是谱意义下的非负平方根。

**命题 22.3（保序和全局半阶稳定性）。** 若 $0\preceq A\preceq B$，则 $A^{1/2}\preceq B^{1/2}$。对任意半正定 $A,B$，有
$$
\|A^{1/2}-B^{1/2}\|_{\rm op}\le\|A-B\|_{\rm op}^{1/2}.
\tag{22.4}
$$

**证明。** 先设 $A,B$ 正定且 $A\preceq B$。沿 $A_\theta=A+\theta(B-A)$，每个矩阵仍正定。在每个 $\theta\in[0,1]$ 处记 $S=A_\theta^{1/2}$。由定理 22.2，平方根沿方向 $E=B-A$ 的导数满足 $SX+XS=E$，再应用 (22.1) 的积分表示，其中每个被积矩阵 $e^{-uS}E e^{-uS}$ 均为半正定，故导数亦为半正定。于是对任意固定向量 $v$，实值函数 $v^*A_\theta^{1/2}v$ 的导数非负，故是非降函数。这证明正定情形保序。在半正定情形，把两边都加 $\epsilon I$ 再令 $\epsilon\downarrow0$；对同一矩阵与其平移，标量界 $0\le\sqrt{\lambda+\epsilon}-\sqrt\lambda\le\sqrt\epsilon$ 可按同一组谱投影直接应用，故其平方根范数收敛，由半正定锥的闭性，保序关系仍成立。

令 $\delta=\|A-B\|_{\rm op}$，则 $A\preceq B+\delta I$。由保序和在 $B$ 的谱上使用 $\sqrt{\lambda+\delta}\le\sqrt\lambda+\sqrt\delta$，得 $A^{1/2}\preceq B^{1/2}+\sqrt\delta I$。交换 $A,B$ 可得反向估计，所以差的谱全部落在 $[-\sqrt\delta,\sqrt\delta]$，即 (22.4)。等号可由标量 $B=0,A=\delta$ 取到。这表明在包含零谱的半正定矩阵范围内，Hölder 指数 $1/2$ 不可统一提高。

## 习题

<div data-mb-exercise="ch22-ex01">

**习题 22.1。** 设 $A=\operatorname{diag}(4,9)$、$E=\begin{pmatrix}1&4\\4&-2\end{pmatrix}$。解出平方根在 $A$ 对方向 $E$ 的导数，逐项核对 Sylvester 方程。

</div>

<div data-mb-exercise="ch22-ex02">

**习题 22.2。** 取 $A=\operatorname{diag}(a,c)$、$B=\operatorname{diag}(b,c)$，其中 $0<a,b\le c$、$a\ne b$。分别检查 (22.2) 的两个上界，判断常数是否可由这组矩阵取等。

</div>

<div data-mb-exercise="ch22-ex03">

**习题 22.3。** 沿用习题 22.1 的 $A,E$，用 $-S^{-1}XS^{-1}$ 计算逆平方根的导数。用上一章的差商公式核对非对角项。

</div>

<div data-mb-exercise="ch22-ex04">

**习题 22.4。** 在正定 $A$ 处，若 $E\succeq0$，证明平方根导数 $X\succeq0$；若进一步 $E\succ0$，证明 $X\succ0$，并说明不必要求 $A,E$ 对易。

</div>

<div data-mb-exercise="ch22-ex05">

**习题 22.5。** 在标量半正定例子寻找参数趋零时的等号情形，证明不能把 (22.4) 统一改成 $C\|A-B\|_{\rm op}^\alpha$（$\alpha>1/2$、$C$ 固定），哪怕只在范数不超过一的范围内。

</div>

[本章习题解答](SOLUTIONS.md#第二十二章)
