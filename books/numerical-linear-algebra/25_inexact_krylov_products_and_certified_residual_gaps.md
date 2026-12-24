# 第二十五章　小最小二乘说残差已为零，原方程还剩多少误差

GMRES 的小问题通常比真正重算一次原残差便宜，因而人们容易把它当作停止信号。但若外层的矩阵向量乘法也由近似算法算出，小问题实际看到的是一批偏离真实的列。即使正交化一点没错，一个小残差也可能只是说明这些近似列拼得很好。本章把偏差列逐项写进残差恒等式，给出一个能直接检查的停止预算，并说明何时必须重新读原方程。

## 25.1 每个乘法偏差的影响，要乘回其系数

沿用上一章符号，搜索方向 $z_j$ 已实际保存。真实乘积为 $A z_j$，而算法得到的是 $w_j=A z_j+e_j$。用这些实际收到的列构造 Arnoldi 关系。若正交化精确，设 $E_k=[e_1,\ldots,e_k]$，有
$$
                         A Z_k+E_k=V_{k+1}\overline H_k .
 \tag{25.1}
$$
这里 $e_j$ 是乘法误差向量；下面 $e_{\mathrm{first}}$ 专指小空间的第一个坐标向量。给定形成的系数 $y$，记 $g=\beta e_{\mathrm{first}}-\overline H_k y$、$x=x_0+Z_k y$。若初始残差也不是完整精确的，统一写成 $r_0=\beta v_1+e_{\mathrm{init}}$。

**定理 25.1（原残差与报告残差的差）。** 若 $\|e_j\|_2\le\epsilon_j$、$\|e_{\mathrm{init}}\|_2\le\epsilon_{\mathrm{init}}$，则
$$
 \begin{aligned}
 r=b-Ax&= V_{k+1}g+e_{\mathrm{init}}+E_k y,\\
 \big|\,\|r\|_2-\|g\|_2\,\big|
             &\le\epsilon_{\mathrm{init}}+\sum_{j=1}^k\epsilon_j|y_j| .
 \end{aligned}
 \tag{25.2}
$$

**证明。** 在 $r=r_0-AZ_k y$ 中代入 (25.1) 与 $r_0$ 的表示即得恒等式。因 $V_{k+1}$ 列正交，$\|V_{k+1}g\|_2=\|g\|_2$；双向三角不等式把两个范数的差控制在误差向量长度以内，逐列对 $E_k y$ 再用三角不等式即得。$\square$

因此 $\|g\|_2+\epsilon_{\mathrm{init}}+\sum_j\epsilon_j|y_j|$ 是真残差的上界；只要它小于规定的残差容差，拿这组数据就足以验收。反向也可给下界：从 $\|g\|_2$ 扣去误差预算再与零取较大者。这个估计关于最终系数的一列一列控制，是[非精确 Krylov 方法分析](https://doi.org/10.1137/S1064827502406415)中的基本关系。

例如实标量系统 $A=b=1$、$x_0=0$、$z_1=1$。若返回的乘积为 $1+\epsilon$、$\epsilon>0$，小问题取 $y=1/(1+\epsilon)$ 后报告残差为零。但真残差为 $\epsilon/(1+\epsilon)>0$，恰达到 $\epsilon|y|$。这里连正交性都没有丢，错误只来自把近似乘积当成了真的。

## 25.2 系数尚未可见时，怎样分配保守预算

若 $\overline H_k$ 满列秩，取薄 QR 分解 $\overline H_k=Q R$，其 $Q$ 列正交、$R$ 为可逆的上三角阵。下式给出两种不用事先知道 $y$ 每个分量的控制：
$$
       |y_j|\le \beta\|\mathbf e_j^{\mathsf T}R^{-1}\|_2,
       \qquad
       \sum_j\epsilon_j|y_j|
          \le \frac{\beta}{\sigma_{\min}(\overline H_k)}
                           \left(\sum_j\epsilon_j^2\right)^{1/2} .
 \tag{25.3}
$$
此处 $\mathbf e_j$ 表示第 $j$ 个坐标向量。第一界来自 $y=R^{-1}Q^{\mathsf T}(\beta e_{\mathrm{first}})$；第二界把逐列预算用 Cauchy–Schwarz 合并，再由 $\|Q^{\mathsf T}(\beta e_{\mathrm{first}})\|\le\beta$ 控制 $\|y\|$。要把第二种界当作证明，分母必须用已知或已验证的正下界，不能把一个粗算奇异值直接当下界。若小矩阵秩亏或秩无法验证，仍可用 (25.2) 对实际候选逐列计算误差预算；不能盲用 (25.3)。

若目标是分配后续乘法精度，可用当前或预测的系数估计给各列设预算，但那只是选择策略，不是收敛证书。随后的新基、秩判定和重启都有可能改变系数；验收时必须重新带入对应这一份候选的实际数据。

## 25.3 正交性也有误差时，要和乘法偏差一起记账

**推论 25.2（不完全正交时的可信区间）。** 若实际基矩阵为 $V$，已知 $\|V^{\mathsf T}V-I\|_2\le\omega<1$，并在 $E$ 中包含实际关系 $A Z=V\overline H-E$ 的**全部列缺差**，令 $D=\epsilon_{\mathrm{init}}+\sum_j\epsilon_j|y_j|$，则
$$
       \max(0,\sqrt{1-\omega}\|g\|_2-D)
          \le \|r\|_2
          \le \sqrt{1+\omega}\|g\|_2+D .
 \tag{25.4}
$$

**证明。** 由 Gram 矩阵的二次型界，$\|Vg\|_2$ 在 $\sqrt{1-\omega}\|g\|_2$ 与 $\sqrt{1+\omega}\|g\|_2$ 之间。残差表示 $r=Vg+e_{\mathrm{init}}+E y$ 仍成立，逐项估计其余向量后用双向三角不等式即可。$\square$

若不能可靠地估计每列缺差，最简单的停止途径是对已形成的 $x$ 重算 $\widehat r$，再用 $\|r-\widehat r\|_2\le\delta$ 给独立上界 $\|\widehat r\|_2+\delta$。若不达标，可以用这个更可靠的残差重新开始一轮；不该报告旧的小问题已经收敛。若矩阵 $A$ 自身只能近似应用，重算也仍需一个误差上界，否则并未消除这个问题。

**推论 25.3（真残差的范数型后向解释）。** 若 $D_0=\|A\|_2\|x\|_2+\|b\|_2>0$，使 $(A+\Delta A)x=b+\Delta b$ 成立所需的最小共同相对扰动上界为
$$
 \eta_*=\min\left\{\eta\ge0:\;\exists\,\Delta A,\Delta b,\quad
   \substack{\Delta A x-\Delta b=r\\
   \|\Delta A\|_2\le\eta\|A\|_2,\ \|\Delta b\|_2\le\eta\|b\|_2}\right\}
                         =\frac{\|r\|_2}{D_0}.
$$

**证明。** 方程要求 $r=\Delta A x-\Delta b$，于是必要地有 $\|r\|_2\le\eta D_0$。若 $r=0$ 取两扰动为零。若 $r\ne0$，令 $\widehat r=r/\|r\|_2$、$\eta=\|r\|_2/D_0$。若 $x\ne0$，取 $\Delta A=\eta\|A\|_2\widehat r\,x^{\mathsf T}/\|x\|_2$；若 $x=0$，取 $\Delta A=0$。再取 $\Delta b=-\eta\|b\|_2\widehat r$，两项合起来恰得到 $r$ 且满足范数预算。$\square$

因此小残差读数本身不是后向精度证书；在确认或围住真残差后，才能把它有根据地解释成原问题的输入扰动。

## 习题

<div data-mb-exercise="ch25-ex01">

**25.1** 在标量 $A=b=1$ 的例子里，改为返回 $w=1-\epsilon$，$0<\epsilon<1$。求候选、报告残差和真残差；(25.2) 的估计是否仍然取等？

</div>

<div data-mb-exercise="ch25-ex02">

**25.2** 若两列误差的范数都为 $10^{-3}$，系数 $y=(3,-4)^{\mathsf T}$、初值精确、$\|g\|=0.002$。用 (25.2) 给真残差区间；若额外知道两列误差向量正交，如何缩小该区间？

</div>

<div data-mb-exercise="ch25-ex03">

**25.3** 令 $A=\operatorname{diag}(2,1)$、$b=(1,0)^{\mathsf T}$、$x=(0.4,0)^{\mathsf T}$。求 (25.5) 的精确值，写出一对达到此值的扰动并直接代回验证。

</div>

<div data-mb-exercise="ch25-ex04">

**25.4** 已验证 $\omega=0.01$、$\|g\|_2=0.012$，初值误差至多 $0.0001$，加权列误差之和至多 $0.0004$。分别判断当容差为 $0.013$ 和为 $0.011$ 时，当前证据能否验收或拒绝。

</div>

<div data-mb-exercise="ch25-ex05">

**25.5** 薄 QR 中 $R=\begin{pmatrix}2&1\\0&1\end{pmatrix}$、$\beta=3$。计算 (25.3) 的两个行系数上界。若希望矩阵乘法部分的残差间隙至多 $\tau$，各给两列半份预算，怎样选 $\epsilon_1,\epsilon_2$？

</div>

[本章习题解答](SOLUTIONS.md#第二十五章)
