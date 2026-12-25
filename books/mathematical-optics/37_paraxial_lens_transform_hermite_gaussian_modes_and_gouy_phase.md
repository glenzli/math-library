# 第三十七章　把发散的光束缩回同一尺度，Gouy 相位就变成振子谱

高斯束穿过腰面后越来越宽，若每张横截面都把它缩到同一宽度，再去掉共同的波前弯曲，图样看起来就不再发散。然而复振幅还在转相位；而且两种不同横向模即使同束共轴，也不会积累同一个相位。这个效果可直接由旁轴方程解出，不必把它加成经验拟合项。下面做一次精确的缩放和时间重标，把自由传播变成一个二维谐振子的演化，再用振子的构造法算出各模共同缩放、相对相位和远场之间的关系。

## 1　只改横向坐标与波前参考

在均匀介质中，去掉载波 $e^{ikz}$ 后的复包络 $u$ 满足
$$
 i\partial_z u=-\frac1{2k}\Delta_{\mathbf x}u,\qquad
 \mathbf x\in\mathbb R^d,\quad k>0 .
$$
物理横截面主要用 $d=2$。任选参考横向尺度 $s>0$，令 $\mathbf X=\mathbf x/s,\ \tau=z/(ks^2)$，并取 $U(\tau,\mathbf X)=s^{d/2}u(z,s\mathbf X)$ 以保持平方范数。则自由方程是 $i\partial_\tau U=-\tfrac12\Delta_{\mathbf X}U$。

**命题 37.1（自由传播的透镜变换）。** 设
$$
 b(\tau)=(1+\tau^2)^{1/2},\qquad
 \theta(\tau)=\arctan\tau,\qquad \mathbf Y=\mathbf X/b(\tau).
$$
作变换
$$
 U(\tau,\mathbf X)
  =b^{-d/2}e^{\,i(b'/2b)|\mathbf X|^2}V(\theta,\mathbf Y).
 \tag{37.1}
$$
则 $U$ 满足自由旁轴方程，恰当且仅当 $V$ 满足
$$
 i\partial_\theta V=H_{\rm osc}V,\qquad
 H_{\rm osc}=\tfrac12(-\Delta_{\mathbf Y}+|\mathbf Y|^2).
 \tag{37.2}
$$
每个传播截面的变换是 $L^2$ 等距的，且在 $\tau=0$ 恒等。

**证明。** 先对光滑快速衰减包络计算。用 $\partial_\tau\mathbf Y=-(b'/b)\mathbf Y$、$\nabla_{\mathbf X}V=b^{-1}\nabla_{\mathbf Y}V$；线性梯度项被二次相位的梯度抵消，维数项 $d b'/2b$ 被幅度导数抵消。结果为
$$
 \left(i\partial_\tau+\tfrac12\Delta_{\mathbf X}\right)U
 =b^{-d/2}e^{\,i(b'/2b)|\mathbf X|^2}
 \left[i\theta'\partial_\theta V+\frac{1}{2b^2}\Delta_{\mathbf Y}V
                  -\frac{bb''}{2}|\mathbf Y|^2 V\right].
$$
$\theta'=b^{-2}$、$b''=b^{-3}$，所以等价于 (37.2)。平方模的 Jacobian 为 $b^d$，恰与幅度平方相消；又 $b(0)=1,b'(0)=0,\theta(0)=0$。由傅里叶自由传播及振子模式的酉演化，两侧的公式按 $L^2$ 连续延拓。$\square$

这里没有实际插入一枚透镜：是把传播截面重新做坐标缩放并扣掉共同曲率。物理传播坐标里的曲率相位是 $k|\mathbf x|^2/(2R(z))$，其中 $z_R=ks^2$、$R(z)=z+z_R^2/z$，在 $z=0$ 取其倒数为零。$s$ 是这里选定的腰面尺度；以别的强度半径定义腰宽时，$z_R$ 的写法要随归一化一起换，而不是无条件多乘某个因子。

## 2　直角坐标下的模态和相对 Gouy 相位

对一维变量 $y$，令 $A=(y+\partial_y)/\sqrt2$、$A^\dagger=(y-\partial_y)/\sqrt2$。定义 $h_0(y)=\pi^{-1/4}e^{-y^2/2}$ 和 $h_n=(A^\dagger)^n h_0/\sqrt{n!}$。$A h_0=0$，$[A,A^\dagger]=1$，且 $H_{\rm osc}^{(1)}=A^\dagger A+1/2$；所以归一化的 $h_n$ 是能量 $n+1/2$ 的本征函数，不同阶正交。完备性也可由构造见到：它们的有限线性张成包括任意多项式乘 $e^{-y^2/2}$；若 $g\in L^2$ 对此全正交，则整个函数 $\int\bar g(y)e^{-y^2/2}e^{\zeta y}dy$ 在零处的导数都为零，因而处处为零。在纯虚 $\zeta$ 上用 Fourier 唯一性，得 $g=0$。

**定理 37.2（Hermite–Gaussian 传播基）。** $d=2$ 时，腰面初值 $\Phi_{mn}(\mathbf X)=h_m(X_1)h_n(X_2)$ 的传播为
$$
 U_{mn}(\tau,\mathbf X)
 =\frac1b e^{i\tau|\mathbf X|^2/(2b^2)}
          e^{-i(m+n+1)\theta}\,
          \Phi_{mn}(\mathbf X/b).
 \tag{37.3}
$$
各模式在同一截面仍构成正交归一基。除去共同曲率后，总阶 $m+n=N$ 的 Gouy 相位是 $-(N+1)\theta(z)$。两个模式同轴叠加时，只要总阶相同，它们不会因自由传播获得相对 Gouy 相位。

**证明。** 二维振子是两个一维振子的和，$\Phi_{mn}$ 是能量 $N+1$ 的本征函数；在 $\theta$ 下只乘 $e^{-i(N+1)\theta}$。代入 (37.1) 即得；两个维度的张量积完备，变换的等距性保持基的完备与正交。相对相位是同一平面去掉载波和共同曲率之后取两个复系数的相位之差，正等于 $-(N_2-N_1)\theta$。$\square$

例如，$\Phi_{10}$ 和 $\Phi_{00}$ 的叠加随 $z$ 跨过 $0$ 时会改变量叠加的相对相位；不能因为照片里的两个光斑都按同一个 $b$ 放大，就把这个相对相位也当成相同。反过来 $\Phi_{10}$ 与 $\Phi_{01}$ 的任意固定叠加，归一化横坐标中的图案不变。绝对相位依赖约定；仅用一束的总强度图不能观察其整体 Gouy 相位。

## 3　几个能核对的尺度

未归一化的实际横坐标有同一个尺度扩张 $s b$。对 $\Phi_{mn}$，腰面的单轴强度矩可用 $y=(A+A^\dagger)/\sqrt2$ 得 $\langle y^2\rangle=m+1/2$ 或 $n+1/2$；传播中由 (37.3) 放大 $b^2$。一般叠加不同阶时，不能对归一化坐标中的图案强行套同一个形状不变结论，因为各项再乘了不同的 Gouy 相位。连接自由和束缚二次演化的变换背景可参看 [Niederer 的原始论文](https://doi.org/10.5169/seals-114478)。

## 4　习题

<div data-mb-exercise="ch37-ex01">

**37.1　直接检验基模。** 将 $d$ 维基模初值 $\pi^{-d/4}e^{-|\mathbf X|^2/2}$ 代入 (37.1)，证明传播等于 $\pi^{-d/4}(1+i\tau)^{-d/2}\exp[-|\mathbf X|^2/(2(1+i\tau))]$，并直接对该式检查自由旁轴方程。

</div>

<div data-mb-exercise="ch37-ex02">

**37.2　只比基模多一阶。** 写出 $\Phi_{10}$ 在腰面上的显式形式，并求它与 $\Phi_{00}$ 在同一传播平面去掉共同曲率后的相位差。在 $z=z_R$ 时值是多少？指出强度的节点线在何处。

</div>

<div data-mb-exercise="ch37-ex03">

**37.3　两种同阶模式不会凭空旋转。** 取腰面初值 $\cos\alpha\,\Phi_{10}+\sin\alpha\,\Phi_{01}$，两系数都为实。识别其节点线；传播后以 $\mathbf X/b$ 为坐标时，该线旋转了多少？

</div>

<div data-mb-exercise="ch37-ex04">

**37.4　单轴二阶矩和发射度。** 对一维 $h_n$，用升降算子求 $\langle y^2\rangle,\ \langle(-i\partial_y)^2\rangle$ 及对称交叉矩。再换回腰面物理坐标 $x=sy$ 和角谱波数 $\kappa=-i\partial_x$，分别求使用波数和使用旁轴方向 $p_x=\kappa/k$ 时的发射度。

</div>

<div data-mb-exercise="ch37-ex05">

**37.5　为什么无限远的缩放图就是 Fourier 图。** 使用 $\mathcal F_d f(\xi)=(2\pi)^{-d/2}\int e^{-i\xi\cdot x}f(x)dx$。先由升算子证明 $\mathcal F_1h_n=(-i)^n h_n$，再证明当 $\tau\to+\infty$ 且使用归一化坐标、去掉共同曲率时，$V(\theta(\tau))$ 在 $L^2$ 中趋于 $e^{-id\pi/4}\mathcal F_d U(0)$。

</div>
