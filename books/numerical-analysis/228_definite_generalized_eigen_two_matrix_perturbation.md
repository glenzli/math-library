# 第二百二十八章 对称定广义特征值的双系数扰动与结构化后向误差

上一章在精确正定度量中认证了广义特征对残差。实际求解时，系数 $A$ 和度量矩阵 $B$ 可能同时受到舍入、组装或输入扰动。下面直接从广义 Rayleigh 商建立排序特征值的误差界，并说明固定度量下如何构造最小谱范数的对称后向扰动。核心是把对 $A$ 的误差与对分母度量的误差区分开来，而不是简单相加原系数的矩阵范数。

## 228.1 在原度量上量化两个对称系数的误差

设 $A=A^T,B=B^T\succ0$，真实排序广义特征值为 $\lambda_1\le\cdots\le\lambda_n$。扰动后

$$
\widetilde A=A+E,\qquad \widetilde B=B+F
$$

其中 $E,F$ 均对称。定义 $S=B^{1/2}$、$C=S^{-1}AS^{-1}$，并给定已证的白化尺度

$$
\alpha\ge\|S^{-1}ES^{-1}\|_2,\qquad
\beta\ge\|S^{-1}FS^{-1}\|_2,\qquad 0\le\beta<1 .
$$

由 $\beta<1$，$\widetilde B=B^{1/2}(I+S^{-1}FS^{-1})B^{1/2}\succ0$。对任意非零 $x$，令 $\mathcal Q(x)=x^TAx/(x^TBx)$、$\widetilde{\mathcal Q}(x)=x^T\widetilde A x/(x^T\widetilde Bx)$。白化尺度控制

$$
|x^TEx|\le\alpha x^TBx,\quad
|x^TFx|\le\beta x^TBx.
$$

将两个 Rayleigh 商相减，可得

$$
|\widetilde{\mathcal Q}(x)-\mathcal Q(x)|
=\left|\frac{x^TEx-\mathcal Q(x)x^TFx}{x^T(B+F)x}\right|
\le\frac{\alpha+\beta|\mathcal Q(x)|}{1-\beta}.
$$

这是逐方向的有限扰动界，无需微分或特征值简单性条件。若另有共同白化范数上界 $M\ge\|C\|_2$，由 $|\mathcal Q(x)|\le M$ 得统一误差 $D=(\alpha+\beta M)/(1-\beta)$。

**定理（双系数排序特征值误差）。** 在上述条件下，扰动后的排序广义特征值 $\tilde\lambda_j$ 满足

$$
|\widetilde\lambda_j-\lambda_j|\le D,\qquad j=1,\ldots,n.
$$

**证明。** 对每个非零方向都有 $\mathcal Q(x)-D\le\widetilde{\mathcal Q}(x)\le\mathcal Q(x)+D$。分别在任意固定维数的子空间上取最大值，再对所有此类子空间取最小值，由两个广义特征值问题的极小极大原理得 $\lambda_j-D\le\widetilde\lambda_j\le\lambda_j+D$。证毕。

如果已知 $B\succeq b_0I$，可以粗略地从普通谱范数界取 $\alpha=\|E\|_2/b_0$、$\beta=\|F\|_2/b_0$。当 $B$ 病态时，这样的统一转换可能远比实际白化方向误差保守。

## 228.2 正定谱在相对矩阵序扰动下的双侧界

若进一步有 $A\succeq0$，并已认证

$$
-\gamma A\preceq E\preceq \gamma A,\qquad
0\le\gamma<1,\qquad -\beta B\preceq F\preceq\beta B,
$$

则全部原 Rayleigh 商非负，而且扰动后的矩阵也是半正定的。逐方向直接比较分子、分母，可得

$$
\frac{1-\gamma}{1+\beta}\mathcal Q(x)\le
\widetilde{\mathcal Q}(x)\le
\frac{1+\gamma}{1-\beta}\mathcal Q(x).
$$

同样应用极小极大原理，

$$
\frac{1-\gamma}{1+\beta}\lambda_j
\le\tilde\lambda_j\le
\frac{1+\gamma}{1-\beta}\lambda_j.
$$

这给正特征值的相对扰动证书，且若 $\lambda_j=0$ 则只能有 $\tilde\lambda_j=0$（原因是相对矩阵序条件同时保留了原零空间）。这里非负条件不可省略：负的 Rayleigh 商在与正分母上下界相除时，不等式方向的变化不同。若 $A$ 不定，应使用上一节一般的有限扰动界，或对特定正负谱方向重新分析。

## 228.3 保持对称结构的固定度量后向误差

给定实数 $\theta$、非零实向量 $x$，暂将 $B$ 固定不变，记原残差 $r=Ax-\theta Bx$。问题是在原矩阵上找一个对称扰动 $E$，使 $(A+E)x=\theta Bx$，并让它的白化范数 $\|S^{-1}ES^{-1}\|_2$ 尽可能小。白化后设 $v=Sx$、$s=S^{-1}r$，则需寻找实对称矩阵 $D=S^{-1}ES^{-1}$ 满足 $Dv=-s$。

任何这样的 $D$ 都有 $\|D\|_2\ge\|s\|_2/\|v\|_2$。这个下界事实上可达到，甚至可以只在二维子空间上改变矩阵。令 $u=v/\|v\|_2$，把 $h=-s/\|v\|_2$ 分解为 $h=a u+b w$，其中 $w$ 是与 $u$ 正交的单位向量、$b\ge0$。若 $b=0$，取 $D=a uu^T$ 即可。若 $b>0$，定义

$$
D=a(uu^T-ww^T)+b(uw^T+wu^T).
$$

它在 $(u,w)$ 的正交基上是 $\begin{pmatrix}a&b\\b&-a\end{pmatrix}$，其他方向全零，故 $Du=h$，谱范数恰为 $\sqrt{a^2+b^2}=\|h\|_2$。于是

$$
\min_{\substack{E=E^T\\(A+E)x=\theta Bx}}
\|S^{-1}ES^{-1}\|_2
=\frac{\|S^{-1}r\|_2}{\|Sx\|_2}
=\frac{\|r\|_{B^{-1}}}{\|x\|_B}.
$$

构造实际原扰动 $E=SDS$ 就达到最小值，且保持实对称性。该结论说明上一章的正确度量残差不仅是特征值距离证书，也是在固定度量下精确的结构化后向误差。它不代表在要求正半定 $A+E$、稀疏结构或同时允许 $B$ 改变的其它模型中仍是同一个最小值；额外限制和允许的误差方向需要另行分析。

## 228.4 简单广义特征值的两矩阵方向导数

设 $\lambda$ 是原正定广义问题的简单特征值，并归一化 $x^TBx=1$。对于 $A+tE,B+tF$，在 $t$ 充分小时后者保持正定。简单广义特征值的行列式零点也为简单，复隐函数定理给可微的局部特征值分支。利用第226章的矩阵多项式公式，或直接对广义特征方程求导，再左乘 $x^T$，得到

$$
\lambda'(0)=x^TEx-\lambda x^TFx .
$$

直接证明中，$x'(0)$ 的项因 $x^TA=\lambda x^TB$ 相消，分母 $x^TBx=1$。特征向量的局部可微选取也可由非零余子式构造，再利用正定归一化得到。特别地，在上述白化尺度下，

$$
|\lambda'(0)|\le\alpha+|\lambda|\beta .
$$

与有限扰动界相比，这里在简单特征值处给实际的一阶方向性信息，不需要用所有特征值的最大幅度代替该 $\lambda$ 本身。它不能直接用在多重根的单一可微分支上；对于重复特征值，上一节的排序误差依然合法。正定性丧失时问题甚至可能产生非实或无穷特征值，所以验证度量的正性是整个认证流程的重要前提。

## 习题

<div data-mb-exercise="ch228-ex01">

已认证 $\alpha=0.02,\beta=0.01,M=10$，求全部排序广义特征值的绝对误差统一界，并判断扰动度量正定性是否得到保证。

</div>

<div data-mb-exercise="ch228-ex02">

设 $A\succeq0$，相对矩阵序误差参数 $\gamma=0.05,\beta=0.02$。原特征值为4，计算对应排序扰动特征值的相对双侧区间。若原特征值等于0，能否保证对应值仍等于0？

</div>

<div data-mb-exercise="ch228-ex03">

取 $A=\operatorname{diag}(2,3)$、$B=I_2$、$\theta=2$、$x=(1,1)^T/\sqrt2$。计算固定度量下的最小结构化对称后向误差，并给出一个达到它的对称扰动矩阵。

</div>

<div data-mb-exercise="ch228-ex04">

取 $A=\operatorname{diag}(2,8)$、$B=\operatorname{diag}(1,2)$，考虑简单广义特征值 $\lambda=4$。若 $E=\operatorname{diag}(0,0.2)$、$F=\operatorname{diag}(0,0.1)$，求相应方向导数，并用标量分式 $(8+0.2t)/(2+0.1t)$ 独立核对。

</div>

<div data-mb-exercise="ch228-ex05">

构造标量 $A<0,B>0$ 且 $\gamma=0$、$0<\beta<1$ 的相对度量扰动例子，说明不能直接把第228.2节非负特征值的双侧公式应用于负特征值。说明本章哪条误差界仍然有效。

</div>

[本章习题解答](SOLUTIONS.md#第二百二十八章)
