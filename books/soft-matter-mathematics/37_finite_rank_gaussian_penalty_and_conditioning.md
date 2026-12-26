# 第三十七章　有限秩 Gaussian 重加权、协方差更新和精确线性条件

一般二次型的行列式可以涉及无穷多个谱值，而有限个线性泛函构成的平方和只涉及有限秩算子。由此可将之前的 Hilbert 空间 Gaussian 重加权化为有限维协方差矩阵运算。更进一步，当二次项的误差尺度趋于零时，可得到满足给定有限组线性条件的 Gaussian 分布。本章仔细区分约束向量落在原随机分布支集内或支集外的情形。

## 37.1　有限秩变换的行列式与协方差

沿用上一章的中心 Gaussian $X\in H$ 和协方差 $C$。令 $U:H\to\mathbb R^m$ 为有界线性算子，$U^*:\mathbb R^m\to H$ 为伴随。设
$$
 \Sigma=UCU^*\ge0,\qquad B=UC^{1/2}.
$$
则 $UX$ 为中心有限维 Gaussian，协方差为 $\Sigma=BB^*$。将 $A=U^*U$ 代入上一章，得到 $K=B^*B$。$B^*B$ 与 $BB^*$ 的正特征值及重数一致：若 $B^*Bv=\lambda v,\lambda>0$，则 $Bv\ne0$ 且为 $BB^*$ 的同特征值向量，逆向映射可用 $B^*/\lambda$。因此由 (36.5)，
$$
 \mathbb E e^{-t\|UX\|^2}=\det(I_m+2t\Sigma)^{-1/2}.
 \tag{37.1}
$$
行列式现在仅在 $\mathbb R^m$ 中计算，包括某些方向方差为零的情形。

**引理 37.1（有限秩逆公式）。** 对 $t\ge0$，
$$
 (I+2tB^*B)^{-1}
   =I-2tB^*(I_m+2tBB^*)^{-1}B .
 \tag{37.2}
$$

**证明。** $I+2tB^*B$ 在 $H$ 上下界一，且自伴，由谱定理可逆；右方有限矩阵同样可逆。将右端乘以 $I+2tB^*B$，展开并用 $(I+2tB^*B)B^*=B^*(I_m+2tBB^*)$，含 $B^*B$ 的两项恰好相消，得恒等算子。证毕。

代回 (36.6)，新协方差为
$$
 C_t=C-2tCU^*(I_m+2t\Sigma)^{-1}UC .
 \tag{37.3}
$$
例如上一章的二维例子取 $U=(1,1)$，$\Sigma=3$。由 (37.3)，$t=1/2$ 时
$$
 C_{1/2}=\begin{pmatrix}2&0\\0&1\end{pmatrix}
          -\tfrac14\begin{pmatrix}4&2\\2&1\end{pmatrix}
         =\begin{pmatrix}1&-1/2\\-1/2&3/4\end{pmatrix}.
$$
原坐标独立，重加权后出现非零交叉协方差；直接缩放原坐标方差不能得到正确的新分布。

## 37.2　围绕非零线性值的 Gaussian 权

任取正定实对称矩阵 $\Gamma\in\mathbb R^{m\times m}$ 和目标 $y\in\mathbb R^m$，定义
$$
 d\mathbb P_{\Gamma,y}
  =\frac{\exp[-\tfrac12(UX-y)^T\Gamma^{-1}(UX-y)]}{Z_{\Gamma,y}}
            d\mathbb P .
 \tag{37.4}
$$
因权重正且不超过一，$0<Z_{\Gamma,y}\le1$。原 Gaussian 允许退化，却不需要对它定义无限维 Lebesgue 密度。引入与 $X$ 独立的中心 Gaussian $\varepsilon\in\mathbb R^m$，协方差 $\Gamma$，并记 $Y=UX+\varepsilon$。$Y$ 的协方差 $D=\Sigma+\Gamma$ 严格正定，有处处正的普通有限维密度。

**定理 37.2（有限线性加权的完整分布）。** 在 (37.4) 中，
$$
 Z_{\Gamma,y}
 =\frac{\sqrt{\det\Gamma}}{\sqrt{\det(\Sigma+\Gamma)}}
        \exp[-\tfrac12 y^T(\Sigma+\Gamma)^{-1}y],
 \tag{37.5}
$$
而 $X$ 是 Gaussian，其均值和协方差为
$$
 m_{\Gamma,y}=CU^*(\Sigma+\Gamma)^{-1}y,\qquad
 C_\Gamma=C-CU^*(\Sigma+\Gamma)^{-1}UC.
 \tag{37.6}
$$

**证明。** $Y$ 在 $X$ 条件下的有限维密度是
$$
 p_\Gamma(y-UX)=(2\pi)^{-m/2}(\det\Gamma)^{-1/2}
       \exp[-\tfrac12(UX-y)^T\Gamma^{-1}(UX-y)].
$$
对 $X$ 取期望得 $Y$ 的密度；两边是 $y$ 的连续函数（左边由有界支配，右边为协方差 $D$ 的 Gaussian 密度），因此其几乎处处相等推广为处处相等。消除常数得到 (37.5)。

令 $L=CU^*D^{-1}$，$R=X-LY$。$\langle R,h\rangle$ 对任意 $h$ 是 Gaussian，且对 $v\in\mathbb R^m$，
$$
 \mathbb E[\langle R,h\rangle v^TY]
      =\langle (CU^*-LD)v,h\rangle=0 .
$$
有限组线性泛函和 $Y$ 联合 Gaussian，零交叉协方差故独立。可分性允许选一组可数规范基，其坐标生成 $H$ 的 Borel $\sigma$ 代数，由有限组独立推广到 $R$ 与 $Y$ 独立。由直接展开，
$$
 \operatorname{Cov}(R)=C-CU^*D^{-1}UC.
$$
所以 $X=R+LY$ 的条件规律可以取为 $R+Ly$ 在每个 $y$ 下的分布。

严谨识别它与 (37.4)：对 $H$ 上有界连续 $\varphi$，利用 $Y$ 在 $X$ 条件下的密度与 Fubini 定理，
$$
 \mathbb E[\varphi(X)\mid Y=y]
    =\frac{\mathbb E[\varphi(X)p_\Gamma(y-UX)]}{p_D(y)}
$$
给出一个版本。另一方面独立残差给出 $\mathbb E[\varphi(R+Ly)]$ 这一版本。两个函数在 $y$ 上都连续（分母处处正），并且 $Y$ 的密度处处正，故它们处处相等。由于有界连续函数标识可分 Hilbert 空间的 Borel 概率测度，(37.4) 正是 $R+Ly$ 的分布，得到 (37.6)。证毕。

这里的条件分布是通常概率意义下的 Gaussian 线性条件规律；在有限维矩阵求逆之外，没有对无限维协方差 $C$ 取不一定存在的有界逆。

## 37.3　误差趋零与严格线性条件

设 $\Gamma=\epsilon I_m$，$\epsilon>0$，记 $\Sigma^+$ 为 $\Sigma$ 的 Moore–Penrose 广义逆，即在正特征方向乘以特征值倒数，在零特征方向取零，令 $P$ 为 $\operatorname{range}\Sigma$ 的正交投影。由于 $\Sigma=BB^*$，对 $v\in\ker\Sigma$ 有 $B^*v=0$，从而 $CU^*v=C^{1/2}B^*v=0$。这说明 $CU^*$ 杀掉全部零特征方向，因此
$$
 L_\epsilon=CU^*(\Sigma+\epsilon I_m)^{-1}
       \longrightarrow L_0=CU^*\Sigma^+
 \quad\text{在算子范数中}.
 \tag{37.7}
$$
直接由有限维正特征方向逐项取极限，零方向恒为零。于是 (37.6) 给均值趋于 $L_0y$，协方差趋于
$$
 C_0=C-CU^*\Sigma^+UC .
 \tag{37.8}
$$

**定理 37.3（硬线性条件的极限及适用范围）。** 当 $\epsilon\downarrow0$，(37.4) 的 Gaussian 分布弱收敛到
$$
 X_0(y)=X-L_0UX+L_0y
 \tag{37.9}
$$
的分布。该分布满足 $UX_0(y)=Py$ 几乎必然。当 $y\in\operatorname{range}\Sigma$ 时，它给出 $UX=y$ 的一个明确条件分布版本；当 $y$ 不在该子空间时，它不是满足 $UX=y$ 的分布。

**证明。** 可以把定理37.2 中的全部分布耦合在同一概率空间上：取与 $X$ 独立的标准 $m$ 维 Gaussian $G$，令误差 $\varepsilon_\epsilon=\sqrt\epsilon G$，则加权分布是
$$
 X_\epsilon(y)=X-L_\epsilon(UX+\sqrt\epsilon G)+L_\epsilon y .
$$
由 (37.7)、$\mathbb E\|UX\|^2<\infty$ 与 $\mathbb E\|G\|^2=m$，它在 $L^2(\mathbb P;H)$ 中趋于 (37.9)，故分布弱收敛。

原观察量 $UX$ 几乎必然在 $\operatorname{range}\Sigma$ 内：对零特征向量每个相应的坐标均为方差零的中心随机变量。又 $UL_0=\Sigma\Sigma^+=P$，故
$$
 U(X-L_0UX+L_0y)=UX-PUX+Py=Py.
$$
对于支集内的任意 $y$，按上面的等式，(37.9) 的分布集中在相应约束纤维上。残差 $X-L_0UX$ 与 $UX$ 独立，因为它们联合 Gaussian 的交叉协方差 $CU^*-L_0\Sigma=CU^*(I-P)$ 为零，理由同定理37.2。因此 $X= (X-L_0UX)+L_0UX$ 给出条件分布的分解公式，其版本正是 (37.9)。这样的条件概率在支集外并不由原联合分布确定，也不能说它满足不兼容的条件。证毕。

例如 $X$ 为一维标准 Gaussian，$UX=(X,X)$。允许条件为 $(a,a)$；给不兼容的 $(a,b)$ 时，误差相同的软权重极限是 $X=(a+b)/2$ 的点质量，而不是同时满足 $X=a,X=b$。事实上
$$
 (X-a)^2+(X-b)^2=2(X-(a+b)/2)^2+(a-b)^2/2.
$$
后一常数在归一化中约掉。因而极限相当于投影目标，而非使一个不可能精确满足的线性条件变为可能。

## 习题

<div data-mb-exercise="ch37-ex01">

**练习 37.1。** 取 $X=(X_1,X_2)$，协方差为 $\operatorname{diag}(1,4)$，$U=(1,1)$。求 $t=1/2$ 时的 (37.1) 与 (37.3)，并检查新协方差是否正定。

</div>

<div data-mb-exercise="ch37-ex02">

**练习 37.2。** 令 $X$ 为一维中心 Gaussian，方差为二，$U=1$，$\Gamma=3$，$y=5$。用 (37.5)–(37.6) 求加权常数、新均值与方差。

</div>

<div data-mb-exercise="ch37-ex03">

**练习 37.3。** 对 $\Gamma=\epsilon I_m$，利用 (37.6) 求加权后 $UX$ 的均值和协方差（用 $\Sigma,\epsilon$ 表示），指出当 $\Sigma$ 存在零特征值时各谱方向的极限。

</div>

<div data-mb-exercise="ch37-ex04">

**练习 37.4。** 取 $X=(X_1,X_2)$ 为独立标准 Gaussian，$U=(1,1)$，对条件 $X_1+X_2=a$ 计算 (37.9) 的均值、协方差，并说明何方向仍有随机涨落。

</div>

<div data-mb-exercise="ch37-ex05">

**练习 37.5。** 令 $X$ 为一维标准 Gaussian，$UX=(X,2X)$，取不兼容目标 $y=(2,1)$。求 $P y$ 与 (37.9) 的极限分布。直接完成软二次型的平方，核对其平均和方差的极限。

</div>
