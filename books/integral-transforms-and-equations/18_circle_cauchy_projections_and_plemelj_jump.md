# 第十八章　同一个圆周积分，从里外逼近为什么差一个原函数

把一个积分核的极点推向圆周，极点在内侧和在外侧时看起来越来越近，但两个极限并不相同。上一章对弱奇异核可以直接估计近处的积分量；这里近处核的绝对值已不可积，必须先利用左右抵消。这样做之后，不但会得到一个主要的奇异积分，还能明确读出从两侧接近时差掉的那一项。

## 18.1　圆周上的三个核：平均、共轭和 Cauchy

圆周 $\mathbb T$ 按逆时针定向，点以 $e^{i\theta}$ 记；将圆周函数写作 $2\pi$ 周期的 $f(\theta)$。令
$$
\widehat f(k)=\frac{1}{2\pi}\int_{-\pi}^{\pi}f(\theta)e^{-ik\theta}\,d\theta,\qquad
C f(z)=\frac1{2\pi i}\int_{\mathbb T}\frac{f(\arg\zeta)}{\zeta-z}\,d\zeta
\quad(|z|\ne 1).
$$
函数值 $f(\arg\zeta)$ 与辐角选取无关。对 $0<r<1$，定义
$$
P_r(t)=\frac{1-r^2}{1-2r\cos t+r^2},\qquad
Q_r(t)=\frac{2r\sin t}{1-2r\cos t+r^2},
$$
卷积均用 $dt/(2\pi)$ 归一化。$P_r$ 在两侧同号、总质量为一；$Q_r$ 为奇函数，总质量为零。正是后一个抵消使趋向主值核成为可能。

**命题 18.1（按侧拆开 Fourier 频率）。** 对 $f\in L^1(\mathbb T)$，有
$$
Cf(z)=
\begin{cases}
\sum_{k\ge0}\widehat f(k)z^k,&|z|<1,\\
-\sum_{k\ge1}\widehat f(-k)z^{-k},&|z|>1.
\end{cases}
\tag{18.1}
$$
令 $c_0=\widehat f(0)$，其在配对半径的值为
$$
\begin{aligned}
Cf(re^{i\theta})&=\tfrac12(P_r*f+c_0+iQ_r*f)(\theta),\\
Cf(r^{-1}e^{i\theta})&=\tfrac12(-P_r*f+c_0+iQ_r*f)(\theta).
\end{aligned}
\tag{18.2}
$$

**证明。** 代入 $\zeta=e^{it}$、$d\zeta=i e^{it}\,dt$，积分核的因子变成 $(1-ze^{-it})^{-1}$。在 $|z|<1$ 展开成非负幂级数；在 $|z|>1$ 先提取负号，再展开成 $-\sum_{k\ge1}z^{-k}e^{ikt}$。两条级数对固定 $z$ 在 $\zeta$ 圆周上一致收敛，可逐项积分，得 (18.1)。又从几何级数分别取实、虚部，有
$$
P_r(t)=1+2\sum_{k\ge1}r^k\cos(kt),\qquad
Q_r(t)=2\sum_{k\ge1}r^k\sin(kt).
$$
代入 (18.2) 的右边，分别留下非负频和带负号的严格负频，常数项只留在内侧，恰与 (18.1) 对应。

## 18.2　主值不直接取绝对值，先减去中心函数值

对 $f\in C^\alpha(\mathbb T)$、$0<\alpha\le1$，按对称角度截断定义圆周 Hilbert 变换
$$
Hf(\theta)=\frac1{2\pi}\operatorname{pv}\!\int_{-\pi}^{\pi}
 f(\theta-t)\cot(t/2)\,dt .
$$
由于奇核在任一对称截去的积分上对常数贡献为零，可把 $f(\theta-t)$ 换为 $f(\theta-t)-f(\theta)$。差量为 $O(|t|^\alpha)$，因此换过后绝对可积。记 $C_+f,C_-f$ 分别为从圆内、圆外的径向边界值。

**定理 18.2（圆周 Plemelj 公式）。** 上述 Hölder 函数的两个径向极限一致存在，并有
$$
C_\pm f=\tfrac12(\pm f+c_0+iHf),\qquad C_+f-C_-f=f.
\tag{18.3}
$$
若 $C_{\rm pv}f$ 表示原 Cauchy 积分在圆上按对称角度取主值，则 $C_\pm f=C_{\rm pv}f\pm f/2$。

**证明。** $P_r\ge0$、总质量一，并在任何避开 $t=0$ 的闭部分上一致趋于零；用 $f(\theta-t)-f(\theta)$ 的一致连续性将卷积切成近处和远处，得 $P_r*f\to f$ 一致。另一方面，$Q_r$ 为奇函数且对 $t\ne0$ 趋向 $\cot(t/2)$，并有 $|Q_r(t)|\le|\cot(t/2)|$，这是用分母下界 $2r(1-\cos t)$ 得到的。减掉中心值后，卷积误差的绝对值有对 $\theta$ 一致的可积支配 $C|t|^{\alpha-1}$，由支配收敛，$Q_r*f\to Hf$ 一致。将两极限代入 (18.2) 即得 (18.3)。最后，在边界点 $z=e^{i\theta}$ 将原积分参数写成 $\zeta=e^{i(\theta-t)}$，反转积分上下限后核为 $(1-e^{it})^{-1}=\tfrac12+\tfrac i2\cot(t/2)$。所以主值为 $(c_0+iHf)/2$，证毕。这里出现的 $\pm f/2$ 来自正核的集中质量，而不是奇核本身的主值。

在 $L^2$ 意义下，(18.2) 同样给有界的边界算子：$H$ 的乘子为 $-i\,\operatorname{sgn}k$，零模为零，$C_+$ 取非负频，$C_-$ 是严格负频投影的负值。证明是先在三角多项式核对系数，再由 Parseval 和三角多项式的稠密性延拓；径向收敛在系数平方和上由 $r^{|k|}\to1$ 与支配收敛给出。这里不由 $L^2$ 收敛断言任意 $L^2$ 数据的所有点都有主值。特别地，下一章求分片解析函数时将保留 Hölder 假设，使跳跃确实能在每点核对。

## 习题

<div data-mb-exercise="ch18-ex01">

**习题 18.1。** 对所有整数 $k$，计算 $f(\theta)=e^{ik\theta}$ 的 $C_+f,C_-f,Hf$。务必分开 $k=0$，并核对跳跃符号。

</div>

<div data-mb-exercise="ch18-ex02">

**习题 18.2。** 取 $f(\theta)=3+2\cos\theta-4\sin(2\theta)$。计算 $Hf$，再分别写出圆内和圆外的 $Cf(z)$。

</div>

<div data-mb-exercise="ch18-ex03">

**习题 18.3。** 在归一化测度的 $L^2(\mathbb T)$ 中证明 $H$ 斜自伴且 $H^2 f=-f+\widehat f(0)$，并确定 $H$ 在哪一类函数上保持范数不变。

</div>

<div data-mb-exercise="ch18-ex04">

**习题 18.4。** 取 $f(\theta)=\mathbf1_{\{0<\theta<\pi\}}$。准确计算 $P_r*f(0)$ 与 $Q_r*f(0)$，说明若去掉 Hölder 条件，不能保证两侧在跳点有有限径向值。

</div>

<div data-mb-exercise="ch18-ex05">

**习题 18.5。** 圆改为 $\{|\zeta-a|=R\}$，仍逆时针定向。通过仿射换元证明对称角度主值的跳跃仍是 $g$，不多出半径 $R$ 因子。写出在这个圆上的外侧归零条件在新坐标中如何表达。

</div>

[本章习题解答](SOLUTIONS.md#第十八章)
