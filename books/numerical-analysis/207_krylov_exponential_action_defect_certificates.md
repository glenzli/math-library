# 第二百零七章 矩阵指数的 Krylov 作用与演化缺陷证书

要计算高维线性系统 $y'=Ay$ 的短时演化，常常并不需要形成整个矩阵指数，只需要它对给定初值 $b$ 的作用 $e^{tA}b$。与第205章接触过的矩阵函数二次型不同，这里要恢复向量，不能直接依靠次数 $2m-1$ 的 Gauss 矩匹配。利用 Krylov 小矩阵可产生一个随时间变化的向量近似；其导数与原方程之间的缺陷则能转化为真正的终点误差证书，即使 $A$ 不是对称矩阵。

## 207.1 只在小 Hessenberg 矩阵上计算指数

令 $A\in\mathbb R^{n\times n}$，$b\ne0$，$\beta=\|b\|_2$。从 $v_1=b/\beta$ 出发作精确 Arnoldi 递推：对 $j=1,\ldots,m$，先把 $Av_j$ 在已经构造的 $v_1,\ldots,v_j$ 上作正交投影，记系数 $h_{ij}=v_i^TAv_j$，再归一化正交余量生成下一列。若第 $m$ 步之前没有恰好停止，则有

$$
AV_m=V_mH_m+h_{m+1,m}v_{m+1}e_m^T,\qquad
V_m^TV_m=I,\quad H_m=V_m^TAV_m .
$$

其中 $H_m$ 是上 Hessenberg 矩阵（第 $i,j$ 元在 $i>j+1$ 时为零），$h_{m+1,m}$ 是最后的正交余量范数。若末步余量恰为0，省略最后一项。对称情形下，精确 Arnoldi 压缩就是第181章的 Lanczos 对称三对角压缩。

定义

$$
y_m(t)=\beta V_me^{tH_m}e_1 .
$$

初值满足 $y_m(0)=b$。计算这个向量只需原矩阵作用及 $m$ 阶小矩阵函数。若 $h_{m+1,m}=0$，列空间是原矩阵不变子空间，$A^jV_m=V_mH_m^j$ 对每个非负整数 $j$ 成立。对指数的绝对收敛幂级数逐项相加，便有 $e^{tA}V_m=V_me^{tH_m}$，此时近似对所有 $t$ 都精确。

## 207.2 演化缺陷不是终点误差，但有积分关系

设缺陷采用符号约定 $r_m(t)=Ay_m(t)-y'_m(t)$。对小矩阵指数求导并利用 Arnoldi 关系，

$$
r_m(t)=\beta h_{m+1,m}v_{m+1}e_m^Te^{tH_m}e_1,
\qquad
\|r_m(t)\|_2=\beta |h_{m+1,m}|\,|e_m^Te^{tH_m}e_1|.
$$

令 $y(t)=e^{tA}b$、$e(t)=y(t)-y_m(t)$，有 $e'(t)=Ae(t)+r_m(t)$ 与 $e(0)=0$。对 $e^{-tA}e(t)$ 求导并积分，得到精确关系

$$
e(t)=\int_0^t e^{(t-s)A}r_m(s)\,ds .
$$

特别是，真误差受整个时间段上的缺陷及原系统的传播稳定性共同影响，而非由终点缺陷单独决定。

**定理（以对数范数控制传播）。** 若实数 $\omega$ 满足

$$
\frac{A+A^T}{2}\preceq \omega I,
$$

则 $t\ge0$ 时 $\|e^{tA}\|_2\le e^{t\omega}$，从而

$$
\|y(t)-y_m(t)\|_2\le
\beta|h_{m+1,m}|\int_0^t e^{(t-s)\omega}|e_m^Te^{sH_m}e_1|\,ds .
$$

**证明。** 对任意初值 $z_0$，令 $z(t)=e^{tA}z_0$。能量导数为 $(\|z(t)\|_2^2)'=z(t)^T(A+A^T)z(t)\le2\omega\|z(t)\|_2^2$。于是 $e^{-2t\omega}\|z(t)\|_2^2$ 非增，取平方根并对单位初值取上确界即得传播界。再应用缺陷积分式及上述范数精确表达式，得到误差界。证毕。

特别地，对称 $A$ 可取 $\omega\ge\lambda_{\max}(A)$；对称半负定时可取0。对一般非正规矩阵，不能把 $\omega$ 换成最大特征值实部而保持同样的常数1。例如

$$
A=\begin{pmatrix}-1&M\\0&-1\end{pmatrix},\qquad
e^{tA}=e^{-t}\begin{pmatrix}1&Mt\\0&1\end{pmatrix}.
$$

特征值均为 $-1$，但对 $M\ne0,t>0$，第二标准基向量的放大倍数是 $e^{-t}\sqrt{1+M^2t^2}>e^{-t}$。可以取 $\omega=-1+|M|/2$，这是对称部分的最大特征值，而不是谱的最大实部。

## 207.3 给积分一个可直接计算的上界

小矩阵 $H_m$ 的对称部分也满足同样的上界 $\omega I$，因为它是原对称部分在正交基上的压缩。因此 $|e_m^Te^{sH_m}e_1|\le e^{s\omega}$，给出简单的后验界

$$
\|y(t)-y_m(t)\|_2\le \beta|h_{m+1,m}|\,t e^{t\omega}.
$$

它不体现小步下的高阶性质。利用 Hessenberg 结构，从 $e_1$ 出发乘 $H_m$ 一次最多扩大一个非零坐标，故 $e_m^TH_m^je_1=0$ 对 $0\le j<m-1$ 成立。若 $L\ge\|H_m\|_2$，由指数级数得到

$$
|e_m^Te^{sH_m}e_1|
\le \sum_{j=m-1}^\infty\frac{(sL)^j}{j!}
\le e^{sL}\frac{(sL)^{m-1}}{(m-1)!}.
$$

最后一步利用 $(m-1+k)!\ge (m-1)!k!$；当 $m=1$ 时零次幂取1。由于 $(t-s)\omega+sL\le t\max(\omega,L)$，积分后有另一条显式充分界

$$
\|y(t)-y_m(t)\|_2\le
\beta|h_{m+1,m}|\,e^{t\max(\omega,L)}\frac{L^{m-1}t^m}{m!}.
$$

两条界都可合法使用，取较小者。若想更紧，可在仅 $m$ 维的小矩阵上计算或包围整个积分，但数值求积的误差同样要经过认证；只测几个节点不能自动得到严格上界。

## 207.4 浮点近似的缺陷必须包含基关系的误差

假定实际保存的矩阵记为 $V,H$，不要求 $V$ 精确正交，且已经认证

$$
AV-VH=hve_m^T+E,\qquad
\|v\|_2\le\nu,\quad \|E\|_2\le\varepsilon,quad
\|b-\beta Ve_1\|_2\le\delta_0 .
$$

对数学函数 $\widetilde y(t)=\beta Ve^{tH}e_1$，其缺陷由 $\beta(hve_m^T+E)e^{tH}e_1$ 精确给出。令 $B(s)$ 为已认证的 $\|e^{sH}e_1\|_2$ 上界，$d(s)$ 为 $|e_m^Te^{sH}e_1|$ 的上界，仍使用原矩阵的传播界，便有

$$
\|y(t)-\widetilde y(t)\|_2\le
e^{t\omega}\delta_0+
\beta\int_0^t e^{(t-s)\omega}
\bigl(|h|\nu d(s)+\varepsilon B(s)\bigr)\,ds .
$$

这里 $\omega$ 无需从 $V,H$ 推出；若实际小矩阵指数和最后矩阵向量乘法另有已证误差，再加到终点的误差界中。未验证的失正交关系可能破坏上一节的理想简化，不能把单分量缺陷公式作为浮点无条件保证。

## 习题

<div data-mb-exercise="ch207-ex01">

取 $A=\begin{pmatrix}0&0\\1&0\end{pmatrix}$、$b=e_1$。手算一步 Arnoldi、$y_1(t)$、缺陷以及真误差。取合法的对数范数上界，比较简单后验界。

</div>

<div data-mb-exercise="ch207-ex02">

对 $A=\begin{pmatrix}-1&M\\0&-1\end{pmatrix}$，计算对称部分的最大特征值，并证明对任意 $M\ne0$ 和 $t>0$，不能使用 $e^{-t}$ 作为矩阵指数的谱范数上界。

</div>

<div data-mb-exercise="ch207-ex03">

已知 $\beta=1$，末步 Arnoldi 余量系数 $|h_{4,3}|=0.2$，$\omega=0$，$\|H_3\|_2\le2$，目标时间0.1。计算两条显式误差界，指出较紧者。

</div>

<div data-mb-exercise="ch207-ex04">

在第207.4节近似关系下，设 $\omega=0$，$\delta_0=10^{-5}$，$\beta=2$，$|h|\nu=0.01$，$\varepsilon=10^{-4}$，且在 $[0,0.5]$ 上 $d(s)\le0.1$、$B(s)\le1.1$。求数学近似的终点误差界，说明计算小矩阵指数的额外误差如何纳入。

</div>

<div data-mb-exercise="ch207-ex05">

设 $A=\begin{pmatrix}0&-1&0\\1&0&0\\0&1&0\end{pmatrix}$、$b=e_1$。做两步 Arnoldi，计算 $y_2(t)$ 的缺陷与真误差。验证在 $t=\pi$ 时终点缺陷恰为零但真误差不为零。

</div>

[本章习题解答](SOLUTIONS.md#第二百零七章)
