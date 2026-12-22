# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 解。** 逐项求导，再左乘 $R^T$，得到
$$
\dot R(t)=
\begin{pmatrix}
-2\sin(2t)&-2\cos(2t)&0\\
2\cos(2t)&-2\sin(2t)&0\\
0&0&0
\end{pmatrix},
\qquad
R^T\dot R=
\begin{pmatrix}
0&-2&0\\
2&0&0\\
0&0&0
\end{pmatrix}.
$$
按定义 1.1 的叉乘记号和命题 1.2，$\omega=(0,0,2)^T$。由反向变换，
$$
b=R^Ta=(\cos(2t),-\sin(2t),1)^T,\qquad
\dot b=(-2\sin(2t),-2\cos(2t),0)^T.
$$
而 $\omega\times b=(2\sin(2t),2\cos(2t),0)^T$，所以 $\dot b=-\omega\times b$，与式 (1.1) 一致。在 $t=\pi/4$，$\dot R=\operatorname{diag}(-2,-2,0)$，有非零对角元，不是反对称矩阵。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 解。** 对常值曲线 $\omega(t)=u$，式 (1.2) 化为 $u\times Iu=0$。若 $u=0$，等式成立。若 $u\ne0$，叉乘为零当且仅当 $Iu$ 是 $u$ 的标量倍数，也就是 $u$ 是 $I$ 的特征向量。因此零向量和所有非零特征向量恰好给出全部恒定解。

对 $I=\operatorname{diag}(A_1,A_2,A_3)$，若 $Iu=\lambda u$，则 $(A_j-\lambda)u_j=0$ 对每个 $j$ 成立。三个 $A_j$ 两两不等，所以非零分量至多有一个；反之，任一坐标轴上的非零向量都是特征向量。全部定点是三根坐标轴的并集，包括原点。

对 $I=\operatorname{diag}(A,A,C)$ 且 $A\ne C$，对应 $A$ 的特征空间是 $u_3=0$ 的平面，对应 $C$ 的特征空间是第三轴。任一同时具有非零横向分量和非零第三分量的向量，都不可能满足 $Iu=\lambda u$，因为这会同时要求 $\lambda=A$ 和 $\lambda=C$。所以全部定点是该平面与第三轴的并集。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 解。** 命题 1.6 中 $t_0=1$，$(a,b,c)=(0,2,3)$，故 $\nu=(1-3)3/3=-2$。令 $s=t-1$，代入式 (1.3) 得
$$
\omega(t)=(2\sin(2s),\,2\cos(2s),\,3)^T.
$$
因此横向分量沿命题 1.6 所约定的负向转动，从第二轴正向出发，先转向第一轴正向。因 $r=2$ 且 $\nu=-2$，最小正周期是 $2\pi/2=\pi$。到达 $(2,0,3)^T$ 要求 $\sin(2s)=1$、$\cos(2s)=0$，即 $2s=\pi/2+2k\pi$，其中 $k\in\mathbb Z$。最小的正 $s$ 是 $\pi/4$，故所求时刻为 $1+\pi/4$。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 解。** 由定义 1.3 和 $\cos^2\phi+\sin^2\phi=1$，
$$
E=\tfrac12(Ar^2+Cc^2),\qquad M^2=A^2r^2+C^2c^2.
$$
两者都不依赖于 $\phi$，因此非负的长度 $M$ 也不依赖于 $\phi$。第三分量恒为 $c$，直接求导给出
$$
(\dot\omega_1,\dot\omega_2)^T
=\dot\phi\,(-\omega_2,\omega_1)^T.
$$
命题 1.6 的证明表明，第三分量恒为 $c$ 时，式 (1.2) 的其余条件恰好是式 (1.4)，即上式中的 $\dot\phi$ 应换成 $\nu=(C-A)c/A$。因为 $(-\omega_2,\omega_1)^T$ 的长度是 $r>0$，充要条件是 $\dot\phi(t)=\nu$ 对每个 $t\in J$ 成立。

取例题 1.7 的 $A=2$、$C=3$、$r=1$、$c=2$，在 $\mathbb R$ 上取 $\phi(t)=t+t^2$。它仍给出 $E=7$ 和 $M=2\sqrt{10}$。又因 $\phi(0)=0$、$\dot\phi(0)=1$，候选曲线在 $t=0$ 的值为 $(1,0,2)^T$，导数为 $(0,1,0)^T$，二者都与例题的解相同。然而这里自由方程要求 $\dot\phi=1$ 在整个区间上成立，而 $\dot\phi=1+2t$ 只在 $t=0$ 取值 $1$，所以候选曲线不是解。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 解。** 对初值 $(a,b,c)^T$，记 $r^2=a^2+b^2$。定义 1.3 给出
$$
2E_0=Ar^2+Cc^2,\qquad N=A^2r^2+C^2c^2.
$$
令 $s=Cc^2/(2E_0)$。由第一式，$s\in[0,1]$ 且 $Ar^2/(2E_0)=1-s$。第二式除以 $2E_0$，得 $q=A(1-s)+Cs$。因此存在初值的必要条件是
$$
\min(A,C)\le q\le\max(A,C).
$$
反过来，若满足这个条件，则 $s=(q-A)/(C-A)\in[0,1]$，并且所有允许的初值恰好满足
$$
a^2+b^2=\frac{2E_0(1-s)}{A},\qquad
c^2=\frac{2E_0s}{C}.
$$
两个右端均非负，总能选出这样的初值；代回能量和长度的等式即得到指定的 $E_0,N$，所以区间条件也充分。

若 $q$ 严格位于两端之间，则 $0<s<1$，从而 $r>0$ 且 $c\ne0$。初值集合是分别位于 $c$ 两个符号所对应的平面上的两个圆。由命题 1.6，每个圆都是一条完整的非恒定轨道，且两圆上的 $\nu=(C-A)c/A$ 符号相反。若 $q=A$，则 $c=0$，初值集合是平面中的一个圆，但 $\nu=0$，圆上每一点各自是一条恒定轨道。若 $q=C$，则 $r=0$，初值集合只剩第三轴上的两个点，各自也是一条恒定轨道。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 解。** 有 $dQ^1=dq^1$、$dQ^2=dq^2+2q^1\,dq^1$，因此
$$
P_1\,dQ^1+P_2\,dQ^2
=(P_1+2q^1P_2)\,dq^1+P_2\,dq^2 .
$$
按分量与 $p_1\,dq^1+p_2\,dq^2$ 比较，得 $P_2=p_2$、$P_1=p_1-2q^1p_2$。由命题 2.2 这个变换也保持 $\omega$。若误取 $P=p$，则
$$
\sum_i dQ^i\wedge dP_i
=dq^1\wedge dp_1+dq^2\wedge dp_2+2q^1\,dq^1\wedge dp_2 .
$$
最后一项不是在整个坐标区域中恒为零。例如取 $q^1=1$ 并分别代入沿 $q^1$ 与 $p_2$ 的单位坐标向量，其值是 $2$。所以错误的动量变换不保持标准辛形式。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 解。** 由推论 2.7，
$$
p=(1+q^2)v,\qquad
H(q,p)=\frac{p^2}{2(1+q^2)}+\frac12q^2.
$$
Hamilton 方程为
$$
\dot q=\frac{p}{1+q^2},\qquad
\dot p=\frac{q p^2}{(1+q^2)^2}-q=q\dot q^2-q .
$$
把第一式改写为 $p=(1+q^2)\dot q$ 并求导，得 $\dot p=(1+q^2)\ddot q+2q\dot q^2$。和第二式比较后得到 $(1+q^2)\ddot q+q\dot q^2+q=0$。

直接由 $L$ 算 $\partial_q L=qv^2-q$、$\partial_v L=(1+q^2)v$。代入 $v=\dot q$，Euler–Lagrange 方程为 $(1+q^2)\ddot q+2q\dot q^2=q\dot q^2-q$，和前面一样。由于 $1+q^2>0$，两式的动量换算在每个位置上都可逆。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 解。** 求导得 $p=L'(v)=v/\sqrt{1+v^2}$ 和 $L''(v)=(1+v^2)^{-3/2}>0$。动量严格递增，在 $v\to\pm\infty$ 时分别趋于 $\pm1$，所以像集恰为 $(-1,1)$。在这里，$v$ 与 $p$ 同号且 $v=p/\sqrt{1-p^2}$，故
$$
H(p)=p\,v-\sqrt{1+v^2}=\frac{p^2-1}{\sqrt{1-p^2}}=-\sqrt{1-p^2}.
$$
其导数是 $p/\sqrt{1-p^2}=v$，符合定理 2.6。定理只保证局部逆；本例甚至在整个像集上有一个逆，但在像集以外，根本没有对应速度。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 解。** 写 $\omega_0=\sqrt{k/m}$。由 $\dot q=p/m$、$\dot p=-kq$，得 $\ddot q+\omega_0^2q=0$。用初值 $(q_0,p_0)$ 求解，再以 $p=m\dot q$ 求动量，得到
$$
\begin{pmatrix}q(t)\\p(t)\end{pmatrix}
=
\begin{pmatrix}
\cos(\omega_0t)&\dfrac{\sin(\omega_0t)}{m\omega_0}\\[4pt]
-m\omega_0\sin(\omega_0t)&\cos(\omega_0t)
\end{pmatrix}
\begin{pmatrix}q_0\\p_0\end{pmatrix}.
$$
流矩阵行列式为 $\cos^2(\omega_0t)+\sin^2(\omega_0t)=1$。沿方程，
$\dot H=kq\dot q+(p/m)\dot p=kq(p/m)+(p/m)(-kq)=0$，所以二次能量不变。这两个结论分别核对了定理 2.9 与命题 2.4 在该例中的预测。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 解。** 导数矩阵为 $\operatorname{diag}(e^t,e^{-t},1,1)$，所以行列式为 $1$。逐个坐标对计算拉回，
$$
\Psi_t^*\omega=e^t\,dq^1\wedge dp_1+e^{-t}\,dq^2\wedge dp_2.
$$
在第一组坐标向量上评估，保持 $\omega$ 要求 $e^t=1$，即 $t=0$；这个时刻 $\Psi_0$ 确实是恒等变换。任意非零小时间，它虽保持体积却不保持辛形式，与定理 2.9 给出的 Hamilton 流必要条件冲突。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 解。** 同时平移两个构形坐标，即 $\varphi_s(q_1,q_2)=(q_1+s,q_2+s)$。导数矩阵为恒等，所以动量不变，势能也因只依赖差而不变。生成向量为 $(1,1)$，定理 3.3 给出守恒量 $P=p_1+p_2$。记 $M=m_1+m_2$、$\mu=m_1m_2/M$，由构形换算
$$
q_1=Q+\frac{m_2}{M}r,\qquad
q_2=Q-\frac{m_1}{M}r
$$
可将一形式写成
$$
p_1\,dq_1+p_2\,dq_2
=(p_1+p_2)\,dQ+\frac{m_2p_1-m_1p_2}{M}\,dr.
$$
于是相对动量为 $p_r=(m_2 p_1-m_1p_2)/M$。反解为 $p_1=(m_1/M)P+p_r$、$p_2=(m_2/M)P-p_r$。代回动能，两项的交叉项恰好抵消，得到
$$
H=\frac{P^2}{2M}+\frac{p_r^2}{2\mu}+V(r).
$$
所以 $\dot Q=P/M$、$\dot P=0$，质心作匀速运动；相对运动独立地满足 $\dot r=p_r/\mu$、$\dot p_r=-V'(r)$。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 解。** Hamilton 方程为 $\dot q_i=p_i$、$\dot p_i=-k_iq_i$，所以
$$
\dot\ell=p_1p_2-k_2q_1q_2-p_2p_1+k_1q_1q_2=(k_1-k_2)q_1q_2.
$$
若 $k_1=k_2$，它恒为零。若 $k_1\ne k_2$，初值 $q_1=q_2=1$ 就让初始时刻的导数非零，所以不是每条解都守恒。动能总是旋转不变，势能只有在 $k_1=k_2$ 时才对全体旋转不变，因为四分之一圈就把 $(1,0)$ 换成 $(0,1)$，这两个点的势能须相同。结论符合定理 3.3。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 解。** 定半径要求 $p_r=0$ 且 $V_{\mathrm{eff}}'(r)=kr^3-c^2/(mr^3)=0$。唯一正解是 $r_*=(c^2/(mk))^{1/6}$。此时
$$
\dot\theta=\frac{c}{m r_*^2}=\operatorname{sgn}(c)\sqrt{k/m}\,r_*.
$$
又 $V_{\mathrm{eff}}''(r_*)=3k r_*^2+3c^2/(m r_*^4)=6k r_*^2$。线性化方程为 $m\,\delta\ddot r+6k r_*^2\,\delta r=0$，所以径向线性化角频率为 $\sqrt{6k/m}\,r_*$。这是固定 $c$ 的约化系统的频率，不是角度 $\theta$ 的走速。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 解。** 在 $\ell=c$ 的轨迹上，定理 3.6 给出
$$
E=\frac{p_r^2}{2m}+\frac{c^2}{2mr^2}+V(r)
\ge \frac{c^2}{2mr^2}+V_{\min}.
$$
因为 $r>0$ 且 $c\ne0$，必有 $E>V_{\min}$。移项得到
$$
r(t)\ge\frac{|c|}{\sqrt{2m(E-V_{\min})}}>0
$$
对解存在期间每个 $t$ 成立。若 $c=0$，这个能量障碍消失。比如取单位质量与单位弹性系数的平面谐振子，$q(t)=(\cos t,0)$、$p(t)=(-\sin t,0)$ 就解笛卡尔方程，且角动量为零；从 $t=0$ 起它在 $t=\pi/2$ 抵达原点。穿孔平面的极坐标只覆盖抵达前的这一段，原方程本身可继续。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 解。** 由 $\dot q=p/m$、$\dot p=-kq$，有
$$
\dot s=2q^\top p/m,\qquad
\ddot s=2|p|^2/m^2-2ks/m.
$$
能量式给出 $|p|^2=2mE-mks$，因此 $\ddot s+4ks/m=4E/m$。平面上的恒等式 $|q|^2|p|^2-(q^\top p)^2=(q_1p_2-q_2p_1)^2=c^2$ 则给出
$$
\frac{\dot s^2}{4k/m}
=\frac{s|p|^2-c^2}{mk}
=\frac{2E}{k}s-s^2-\frac{c^2}{mk}.
$$
移项完成平方即得题中的第二式。右端是 $s-E/k$ 的正弦运动振幅的平方。因 $c\ne0$，能量 $E>0$，所以恒定半径等价于右端为零，即 $E=|c|\sqrt{k/m}$；此时 $s=E/k$，就是例题的圆轨道。否则 $s-E/k$ 是非零的正弦运动，其角频率为 $2\sqrt{k/m}$、最小正周期为 $\pi\sqrt{m/k}$。这次没有使用小扰动近似。

</div>

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1 解。** 以 $(\eta,\xi)$ 表示 Hamilton 向量场，令（4.2）等于对测试向量 $(\zeta,\nu)$ 的导数 $D_R^{\mathrm b}H\cdot\zeta+\nabla_m H\cdot\nu$。按 $\nu,\zeta$ 独立比较，得到 $\eta=\nabla_m H$、$m\times\eta-\xi=D_R^{\mathrm b}H$。即
$$
\dot R=R\widehat{\nabla_m H},\qquad
\dot m=m\times\nabla_m H-D_R^{\mathrm b}H.
$$
对 $J=Rm$ 求导，前两项叉乘恰抵消，故 $\dot J=-R D_R^{\mathrm b}H$。在题设的势能中，
$$
d_RH(R\widehat\zeta)=\lambda\,a\cdot R(\zeta\times b)
=\lambda\,\zeta\cdot(b\times R^{\mathsf T}a),
$$
故 $\dot J=-\lambda R(b\times R^{\mathsf T}a)=\lambda\,a\times Rb$。它在 $a$ 与 $Rb$ 不共线且 $\lambda\ne0$ 时不为零，所以 $J$ 不再是普遍守恒量。势能选出了一个固定空间方向，不具有原来完整的空间旋转不变性。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2 解。** 写 $\rho=\sqrt{r^2-z^2}$，$m=(\rho\cos\varphi,\rho\sin\varphi,z)$，其中 $|z|<r$。两个坐标切向量为
$$
m_\varphi=(-\rho\sin\varphi,\rho\cos\varphi,0),\qquad
m_z=(-z\cos\varphi/\rho,-z\sin\varphi/\rho,1).
$$
计算 $m_\varphi\times m_z=m$，故由（4.6）有 $\Omega_r(m_\varphi,m_z)=-1$，即 $\Omega_r=dz\wedge d\varphi=d\varphi\wedge d(-z)$。因此正则位置为 $\varphi$ 时，共轭动量应取 $p=-z$，不是 $z$。$h=kz=-kp$，给出 $\dot\varphi=-k,\dot p=0$。另一方面，$m\times\nabla h=k(m_2,-m_1,0)$，是方位角按同一个 $-k$ 转动，二式相符。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3 解。** 命题 4.3 给出 $X_{b\cdot J}$ 的流，是空间旋转 $(R,m)\mapsto(\exp(t\widehat b)R,m)$。所以 $J$ 沿它的导数是 $b\times J$，而 $m$ 的导数为零。故
$$
\{a\cdot J,b\cdot J\}=a\cdot(b\times J)=(a\times b)\cdot J,\qquad
\{f(m),b\cdot J\}=0.
$$
若在体坐标中另取固定向量 $u,v$，式（4.5）给出 $\{u\cdot m,v\cdot m\}=-(u\times v)\cdot m$。前者是空间分量在空间旋转下的正号，后者是体分量在所用左平凡化里的负号；二者不能把所读向量不变、只替换记号来互推。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4 解。** 除两极外，练习 4.2 的 $(\varphi,z)$ 依该顺序给出向外定向，因为 $m_\varphi\times m_z=m$。而 $\Omega_r=-d\varphi\wedge dz$，所以球冠积分为
$$
-\int_0^{2\pi}\int_c^r dz\,d\varphi=-2\pi(r-c).
$$
极点及所选方位角切缝是面积为零的集合，不影响积分；因此该式在 $c=\pm r$ 也成立。整球面向外积分是 $-4\pi r$，从形式取绝对值所得辛面积为 $4\pi r$。辛微分同胚拉回辛形式本身，故也拉回其无符号面积密度；由换元公式，两个辛面积必须相等。正半径不同则面积不同，因此不存在这样的同胚。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5 解。** 由两向量长度相等，可以选择 $R_0\in SO(3)$ 使 $R_0m_0=\mu$。将已知的 $m(t)$ 代入 $\dot R=R\widehat{I^{-1}m(t)}$，这是系数已知的线性矩阵初值问题。它在 $m(t)$ 的整个定义区间有唯一解；由 $\frac{d}{dt}(RR^{\mathsf T})=0$ 和初始行列式为 $1$，解一直在 $SO(3)$ 内。用 Euler 方程对 $Rm$ 求导，得它始终等于 $\mu$。

若两个初始姿态是 $R_0,\widetilde R_0$，取 $Q=\widetilde R_0R_0^{-1}$，则 $Q\mu=\mu$。$QR(t)$ 满足同一个矩阵方程且初值为 $\widetilde R_0$，由唯一性 $\widetilde R(t)=QR(t)$。反过来任意固定的 $Q\in G_\mu$ 均给出允许的重建。若 $m_0$ 是惯量矩阵特征向量，$m_0\times I^{-1}m_0=0$，体动量解恒为 $m_0$，于是
$$
R(t)=R_0\exp\big((t-t_0)\widehat{I^{-1}m_0}\big).
$$
它在垂直于 $I^{-1}m_0$ 的平面上以角速率 $|I^{-1}m_0|$ 旋转；由于这个向量非零，姿态的最小正周期为 $2\pi/|I^{-1}m_0|$。所以体动量在约化空间中是一个定点，原姿态却确实在转。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 解。** 三个差为 $d_{21}=d_{32}=1$、$d_{31}=2$。低能级在 $u_3=0$ 时由（5.3）得 $u_2^2=1/2$，故交点是
$$
(\pm1/\sqrt2,\ \pm1/\sqrt2,\ 0),
$$
两符号独立，按第一分量的符号分为两条轨道，每条各经过两个点。取第一、二分量都为正的点，（5.2）给出 $\dot u=(0,0,r d_{21}/2)=(0,0,1)$。

高能级的关系式为 $2u_1^2+u_2^2=1/2$。在 $u_1=0$ 的交点是 $(0,\pm1/\sqrt2,\pm1/\sqrt2)$，按第三分量的符号分组。在第二、三分量都为正的点，（5.2）给出 $\dot u=(r d_{32}/2,0,0)=(1,0,0)$。由 $h(m)=r^2\lambda/2=2\lambda$，两种能级的能量分别是 $5$ 和 $7$。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2 解。** 以 $\sigma\in\{1,-1\}$ 记极点符号。在 $\sigma e_j$ 附近，用其余两坐标作球面切平面坐标，$u_j=\sigma$ 加二阶小量，因此只需在（5.2）的一阶项中将 $u_j$ 换成 $\sigma$。按顺序选择 $(u_2,u_3)$、$(u_1,u_3)$、$(u_1,u_2)$，得到：
$$
\begin{array}{c|c|c}
\text{平衡点}&\text{线性化矩阵}&\text{特征值}\\ \hline
\sigma e_1&r\sigma\begin{pmatrix}0&-d_{31}\\d_{21}&0\end{pmatrix}
   &\pm i r\sqrt{d_{21}d_{31}}\\
\sigma e_2&r\sigma\begin{pmatrix}0&d_{32}\\d_{21}&0\end{pmatrix}
   &\pm r\sqrt{d_{21}d_{32}}\\
\sigma e_3&r\sigma\begin{pmatrix}0&d_{32}\\-d_{31}&0\end{pmatrix}
   &\pm i r\sqrt{d_{31}d_{32}}.
\end{array}
$$
各矩阵的特征多项式直接由两个非对角元的积给出，极点的符号改变并不影响谱的集合。纯虚值仅说明线性模型中振幅不增长；高阶项仍可产生振幅漂移。比如平面系统 $\dot x=-y+x(x^2+y^2)$、$\dot y=x+y(x^2+y^2)$ 在原点线性化是纯旋转，但半径满足 $\dot\rho=\rho^3$，使任意小的非零初值离开一个固定小圆盘。刚体外侧主轴的非线性稳定要靠命题 5.3 的能量论证。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3 解。** 令 $B_1=\sqrt{(a_3-\lambda)/d_{31}}$、$B_2=\sqrt{(a_3-\lambda)/d_{32}}$。所给参数化使 $u_1=B_1\cos\theta,u_2=B_2\sin\theta$，且 $u_3=\sigma\sqrt{1-B_1^2\cos^2\theta-B_2^2\sin^2\theta}$。用（5.2）的第一式并约去 $\sin\theta$，得
$$
\dot\theta=-r\sqrt{d_{31}d_{32}}\,u_3 .
$$
若 $\sin\theta=0$ 可由第二式验证同样公式。故一周时长为
$$
T_{\mathrm{hi}}(\lambda)=\frac1{r\sqrt{d_{31}d_{32}}}
\int_0^{2\pi}\frac{d\theta}{\sqrt{1-B_1^2\cos^2\theta-B_2^2\sin^2\theta}}.
$$
随着 $\lambda$ 增加，两平方系数都减小，故周期严格递减。$\lambda\uparrow a_3$ 时被积函数一致趋于 $1$，周期趋于 $2\pi/(r\sqrt{d_{31}d_{32}})$。$\lambda\downarrow a_2$ 时，令 $\delta'=1-B_2^2\downarrow0$。在 $\theta=\pi/2+s$ 的小区间，根号内等于 $\delta'+(B_2^2-B_1^2)\sin^2 s\le\delta'+s^2$；对 $s\in[\sqrt{\delta'},b]$ 积分，得到无界的对数下界。因此靠近中间能级时周期趋无穷。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 解。** 当 $\sigma=1$ 时，$\operatorname{artanh}(u_2)=-\omega_*(t-t_0)$，所以从 $1-\varepsilon$ 到 $-(1-\varepsilon)$ 的时间为
$$
\Delta t=\frac{2}{\omega_*}\operatorname{artanh}(1-\varepsilon)
        =\frac1{\omega_*}\log\frac{2-\varepsilon}{\varepsilon}
        =\frac1{\omega_*}\log(1/\varepsilon)+O(1).
$$
速度方程 $\dot u_2=-\omega_*(1-u_2^2)$ 中没有 $u_1$ 的符号；这项选择只把所走的分界弧在同一大圆上换到另一边，不改变这段时间。

</div>

<div data-mb-solution="ch05-ex05-answer" data-mb-for="ch05-ex05">

**练习 5.5 解。** 根号内为 $\delta+c_\delta\sin^2\theta$，其中
$$
c_\delta=P_\lambda^2-Q_\lambda^2=(1-\delta)c_*,\qquad c_*=\frac{d_{32}}{d_{31}}>0 .
$$
四个象限的积分相同。在一个象限取固定 $0<b<\pi/2$。从 $b$ 到 $\pi/2$，由于 $c_\delta\ge c_*/2$（$\delta$ 足够小），积分一致有界。在 $[0,b]$，$\sin\theta$ 与 $\theta$ 可用固定的正常数互相比较，且 $|\sin^2\theta-\theta^2|\le K\theta^4$。由 $x^{-1/2}$ 的导数界，
$$
\left|\frac1{\sqrt{\delta+c_\delta\sin^2\theta}}
-\frac1{\sqrt{\delta+c_\delta\theta^2}}\right|
\le \frac{K'\theta^4}{(\delta+K''\theta^2)^{3/2}}
\le K'''\theta
$$
对 $0<\theta\le b$ 成立。故替换所造成的积分误差为 $O(1)$。替换后的积分为
$$
\int_0^b\frac{d\theta}{\sqrt{\delta+c_\delta\theta^2}}
=\frac1{\sqrt{c_\delta}}\operatorname{arsinh}\!\left(b\sqrt{c_\delta/\delta}\right)
=\frac1{2\sqrt{c_*}}\log(1/\delta)+O(1).
$$
最后一步用 $\operatorname{arsinh}x=\log(x+\sqrt{x^2+1})$，以及 $c_\delta^{-1/2}=c_*^{-1/2}+O(\delta)$，于是多出的 $\delta\log(1/\delta)$ 有界。将一个象限的结果乘 $4/(r\sqrt{d_{21}d_{31}})$，对数系数变成 $2/(r\sqrt{d_{21}d_{32}})=2/\omega_*$，即所求。

</div>

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**练习 6.1 解。** 由 $u\times a=b,\ u\times b=-a$，得到 $b'=-\sin\chi\,a+\cos\chi\,b$。对 $a'$ 先微分两个标量系数，所产生的向量正是 $b'\,d\chi$。其余项与 $b'$ 作内积时，只用 $b\cdot da=\kappa,\ a\cdot db=-\kappa,\ a\cdot da=b\cdot db=0$，得到 $(\cos^2\chi+\sin^2\chi)\kappa$，故 $\kappa'=\kappa+d\chi$。在空间中 $Ra'$ 相对 $Ra$ 转过正角 $\chi$；闭轨两端的 $\chi$ 相同，所以 $\alpha$ 的净变化不变，也可直接用 $\oint_\Gamma d\chi=0$ 核对。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**练习 6.2 解。** 有 $a=(\cos\theta\cos\varphi,\cos\theta\sin\varphi,-\sin\theta)$、$b=(-\sin\varphi,\cos\varphi,0)$。于是 $b\cdot\partial_\theta a=0$、$b\cdot\partial_\varphi a=\cos\theta$，所以 $\kappa=\cos\theta\,d\varphi$。纬圈沿经度递增，环积分为 $2\pi\cos\theta$。北冠面积是 $\int_0^{2\pi}\int_0^\theta\sin\vartheta\,d\vartheta\,d\varphi=2\pi(1-\cos\theta)$，所以环积分恰好等于负面积再加 $2\pi$。这个球坐标标架在北极没有定义，不能跨北冠用同一一形式直接套 Stokes；第六章正文的半球标架则在整个北冠上光滑。两种读法给相同的模 $2\pi$ 旋转。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**练习 6.3 解。** 经度角速度为 $(3/4)(1/2-1/4)=3/16$，故 $T=32\pi/3$。又 $2E/r=(1-9/16)/2+(9/16)/4=23/64$，动力项为 $23\pi/6$。正向球冠面积 $2\pi(1-3/4)=\pi/2$，所以几何项为 $-\pi/2$，净角 $10\pi/3$ 模 $2\pi$ 等于 $4\pi/3$。从空间对称轴进动另算角度 $rT/I_\perp=16\pi/3$，模 $2\pi$ 同为 $4\pi/3$。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**练习 6.4 解。** 记 $\delta=\lambda-a_1$。有 $P_\lambda Q_\lambda=\delta/\sqrt{d_{21}d_{31}}$，并且 $0\le k_\lambda(\theta)\le\delta/d_{21}$，故对全部 $\theta$ 一致地有 $(1+\sqrt{1-k_\lambda})^{-1}=\tfrac12+O(\delta)$（该函数在零附近可微）。式（6.2）的积分为 $\pi+O(\delta)$，乘回 $P_\lambda Q_\lambda$ 得所求。投影椭圆的平面面积是 $\pi P_\lambda Q_\lambda$；小幅时 $u_1=1+O(\delta)$，把平面面积换算成球面面积的系数 $1/u_1$ 的偏离只影响二阶量。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**练习 6.5 解。** 体角速度 $\omega=I^{-1}ru$ 也是 $T$ 周期的。所以 $t\mapsto R(t+T)$ 和 $t\mapsto QR(t)$ 都满足同一方程 $\dot R=R\widehat{\omega(t)}$，在 $t=0$ 相同，由初值唯一性得恒等。于是 $R(kT)=Q^kR(0)$。若某个正时刻姿态回到初始值，则 $u=R^{\mathsf T}\mu/r$ 也返回，故该时刻是最小体周期 $T$ 的整数倍：将其除以 $T$ 后若有正余数，由自治方程唯一性，该余数就会是更小周期。若角度比值为既约分数 $p/q$，最小的 $k$ 使 $Q^k=1$ 是 $q$，所以完整姿态最小周期为 $qT$。无理时不存在这样的正整数，因而没有精确返回。

</div>

## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**练习 7.1 解。** $\cos\theta=1/2,\ \sin^2\theta=3/4$，所以 $\dot\phi=(5-3/2)/(2\cdot3/4)=7/3$，$\dot\psi=3-(7/3)(1/2)=11/6$。轴向角速度 $\dot\psi+\dot\phi\cos\theta=3=s/I_\parallel$。这些值不决定 $\dot\theta$，而且规则进动还要求倾角方程右侧为零；在这个算例中，必须另外有 $\mu=s\dot\phi-I_\perp\dot\phi^2\cos\theta=14/9$ 和 $\dot\theta=0$ 才能在该倾角维持匀速进动。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**练习 7.2 解。** 式（7.6）的进动条件化为 $\Omega^2-6\Omega+2=0$，根是 $3\pm\sqrt7$。相应动量为 $j_\pm=3/2+(3/4)(3\pm\sqrt7)=(15\pm3\sqrt7)/4$。这是同一个 $\theta,s$ 出现在两个不同的 $j$ 上，不是同一个 $j,s$ 给出两个不同的极小倾角；因此和定理 7.3 一致。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**练习 7.3 解。** $j=0,s\ne0$ 保证 $j\ne\pm s$，因此唯一极小点 $z_0$ 存在。式（7.7）的两个分式在 $z=0$ 的导数相消，故 $U'(0)=\mu>0$。由 $U''>0$，导数严格递增，根只能在 $z_0<0$，即 $\theta_0>\pi/2$。小幅倾角摆动的线性化角频率为
$$
\omega_{\rm nut}=\sin\theta_0\,\sqrt{U''(z_0)/I_\perp}.
$$
因 $U'(z_0)=0$，把 $z=\cos\theta$ 代回二阶导数时只剩 $(\sin^2\theta_0)U''(z_0)$ 这一项。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**练习 7.4 解。** 阈值 $4I_\perp\mu=8$。$s=2$ 时 $s^2=4$，势能从直立点向小倾角下降；$s=3$ 时 $s^2=9$，直立点附近为严格极小，势差的二次项系数为 $9/16-1/2=1/16$。$s=\sqrt8$ 时，由式（7.8），势差为 $(1-\cos\theta)^2/(1+\cos\theta)=\theta^4/8+O(\theta^6)$。这是四次而非二次的势垒，仍限制足够低能量的倾角扰动。稳定或不稳定的判定是在固定 $j=s$ 和固定轴动量 $s$ 的约化倾角空间里作的，不等于完整姿态连同两个相位的稳定性结论。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**练习 7.5 解。** 有效势端点发散，以 $z$ 为自变量严格凸，故从唯一极小点向两侧严格上升；把 $z$ 单调变回 $\theta$ 后，任何大于最小值的能级仍恰有两个根，且在两根上 $V'$ 非零。由式（7.5），倾角的往返时间为
$$
T_{\rm nut}=\sqrt{2I_\perp}\int_{\theta_-}^{\theta_+}
                    \frac{d\theta}{\sqrt{E_{\rm red}-V(\theta)}}.
$$
靠近任一端点，$E_{\rm red}-V(\theta)$ 与到该端点的距离同阶，逆平方根可积。该时间之后倾角与其速度返回，但仍需按式（7.3）积分出两个循环角。它们通常不是各自增加 $2\pi$ 的整数倍，因而不能把倾角往返时间直接报成姿态周期。

</div>


## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**8.1** 用第二种公式得 $p=P+aq$、$Q=q$，故 $P=p-aq$，其逆由 $q=Q,\ p=P+aQ$ 给出。混合偏导 $S_{qP}=1$。因 $dQ=dq$，直接算 $p\,dq-P\,dQ=aq\,dq=d(aq^2/2)$。注意原函数 $aq^2/2$ 是 $S-QP$，而不是整个第二种生成函数 $S$。

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**8.2** $p=cQ,\ P=-cq$，所以 $Q=p/c,\ P=-cq$。以 $(q,p)$ 排序，导数矩阵是 $\begin{pmatrix}0&1/c\\-c&0\end{pmatrix}$，可逆。直接有 $dQ\wedge dP=(dp/c)\wedge(-c\,dq)=dq\wedge dp$。图上 $P=-cq$ 使 $(q,P)$ 的投影没有开内点，因此不是图的局部坐标；第二种生成函数不会产生这一张图。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**8.3** $\sum_i dQ^i\wedge dP_i=\sum_i dq^i\wedge dp_i+\sum_{i,j}A_{ij}dq^i\wedge dq^j$。对 $i<j$，末项的对应系数是 $A_{ij}-A_{ji}$，所以保持辛形式恰当 $A$ 对称。此时 $S(q,P)=q^\top P-\tfrac12 q^\top A q$，给 $p=P-Aq$、$Q=q$，即所求变换。混合偏导为 $I$，没有混合坐标奇点。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**8.4** $P=p-hq,\ Q=q+hP$，所以更新矩阵为 $\begin{pmatrix}1-h^2&h\\-h&1\end{pmatrix}$。代入先得
$$
Q^2+P^2-hQP=q^2+hqP+P^2=(P+hq)^2+q^2-hq(P+hq)
=p^2+q^2-hqp.
$$
由于 $|qp|\le(q^2+p^2)/2$，在 $|h|<2$ 时不变量始终至少为 $(1-|h|/2)(q^2+p^2)$，所以所有迭代模长有统一上界。然而从 $(q,p)=(0,1)$ 出发，一步得 $(h,1)$，原能量由 $1/2$ 变成 $(1+h^2)/2$，非零步长时并不保持原能量。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**8.5** $p=P^2/2,\ Q=qP$，且 $S_{qP}=P$。在 $p>0$ 可分别选 $P=\sqrt{2p}$ 或 $P=-\sqrt{2p}$，然后令 $Q=qP$。两支分别取到 $P>0$ 或 $P<0$，逆写成 $q=Q/P,\ p=P^2/2$。二者各自光滑、正则，却对相同 $(q,p)$ 给不同的 $P$，故不能不选支就定义单值变换。到 $p=0$ 时 $P=0$，混合偏导退化，也没有上述逆。

</div>

## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**9.1** 生成函数给 $p=P,\ Q=q-at$，且 $S_t=-aP$。由定理 9.1 得
$$
K=\frac{P^2}{2m}+V(Q)-aP,\qquad \dot Q=P/m-a,\quad \dot P=-V'(Q).
$$
再用 $q=Q+at,\ p=P$，得到 $\dot q=p/m,\ \dot p=-V'(q-at)$，与旧 Hamilton 方程相同。若漏掉 $-aP$，速度的第一条就会多出 $a$。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**9.2** $S_q=P,\ S_t=-P^2/(2m)$，故（9.3）成立，同时 $S_{qP}=1$ 不退化。由 $Q=S_P=q-tP/m$ 得 $(Q,P)=(a,b)$ 在全程为常数，于是 $q(t)=a+tb/m,\ p(t)=b$。在整条一维相空间上，这个混合坐标在每个有限 $t$ 都可逆，没有振子实例那样的时刻退化。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**9.3** 例题的轨迹给出 $t=\pi/2$ 时 $q=P,\ p=-Q$，因此 $(Q,P)=(-p,q)$。第一种生成函数 $F(q,Q)=-qQ$ 有 $p=F_q=-Q,\ P=-F_Q=q$，并有 $F_{qQ}=-1\ne0$。第二种需要 $(q,P)$ 在图上独立，但该时刻 $q=P$，所以它不是一套局部坐标。切换生成函数类型不改变轨迹的连续性。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**9.4** $E=p_0^2/(2m)+a q_0$。在正支 $p(q)=\sqrt{2m(E-aq)}>0$ 上，$dp/dq=-am/p$，所以
$$
\int_{q_0}^q\frac{m}{p(s)}\,ds=\frac{p_0-p(q)}{a}.
$$
因初时 $q=q_0,t=0$，（9.7）给 $Q=0$，故飞行时间为 $(p_0-p(q))/a$，即 $p(t)=p_0-at$。它和 $\dot p=-a$ 完全一致。当 $t=p_0/a$ 时 $p=0,\ q=E/a$，正支抵达转向点；之后不能再用这个取正平方根的混合坐标继续轨迹。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**9.5** $S_q,S_P,S_{qP}$ 都不受只随时间变化的项影响，所以相空间变换及其局部可逆性完全不变。而 $S_t$ 变成 $S_t+r'$，定理 9.1 使新 Hamilton 量从 $K$ 变成 $K+r'$。若原 $K(t,Q,P)=\kappa(t)$，取 $r(t)=-\int_{t_0}^t\kappa(s)\,ds$，则新的 $K$ 为零，正是式（9.3）；混合偏导仍可逆，故得到完全积分。

</div>

## 第十章

<div data-mb-solution="ch10-ex01-answer" data-mb-for="ch10-ex01">

**解 10.1。** 极坐标的动能为 $\tfrac12 m\dot r^2+\tfrac12 mr^2\dot\theta^2$，故 $I(r)=mr^2$、$A=0$。有效势为 $V_\mu(r)=kr^2/2+\mu^2/(2mr^2)$。其导数 $kr-\mu^2/(mr^3)$ 在正半轴只有一个零点 $r_0=(\mu^2/(mk))^{1/4}$。取 $r(t)\equiv r_0$ 重建，得角速度 $\dot\theta=\mu/(mr_0^2)$。有效势二阶导数是 $k+3\mu^2/(mr^4)$，在 $r_0$ 为 $4k$，所以 $m\,\delta\ddot r=-4k\,\delta r$，小振动角频率为 $2\sqrt{k/m}$。若 $\mu=0$，则 $kr>0$ 对所有 $r>0$ 成立，没有正半径的平衡；坐标排除的原点不是一条正半径圆轨道。

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

**解 10.2。** $A'=-c(y\,dx+x\,dy)$。因此 $R_\mu'=R_\mu-\mu c\frac{d}{dt}(xy)$；由于 $A'=-d(cxy)$，有 $dA'=0$，未产生任何转向项。固定初始时刻 $0$，形状解是 $q(t)=q(0)+t v(0)$，旧角速度为 $\mu/I_0$。新角速度从 (10.2) 的被积项得到 $\dot\theta'=\mu/I_0+c\frac{d}{dt}(xy)$，故
$$
\theta'(t)=\theta'(0)+\mu t/I_0+c\bigl(x(t)y(t)-x(0)y(0)\bigr)\pmod {2\pi}.
$$
这与把旧重建角加上 $cx(t)y(t)$ 一致；非零的一形式不等于非零的曲率。

</div>

<div data-mb-solution="ch10-ex03-answer" data-mb-for="ch10-ex03">

**解 10.3。** 转速参数 $\mu\kappa/m=3$，速度为 $(4\cos(3t),-4\sin(3t))$。积分并代入初值得
$$
x(t)=\tfrac43\sin(3t),\qquad y(t)=\tfrac43(\cos(3t)-1).
$$
所以 $x^2+(y+4/3)^2=(4/3)^2$，圆心 $(0,-4/3)$，半径 $4/3$。形状动能为 $\tfrac12\cdot2\cdot 4^2=16$，角方向动能为 $\mu^2/(2I_0)=9/2$，故完整能量为 $41/2$。这里 $\theta$ 的重建会动，但不会让这两部分能量随时间交换，因为 $I_0$ 不变。

</div>

<div data-mb-solution="ch10-ex04-answer" data-mb-for="ch10-ex04">

**解 10.4。** 形状圆顺时针运动，周期 $T=2\pi m/(\mu\kappa)$。积分重建式给
$$
\Delta\theta=\mu T/I_0-\oint A\pmod{2\pi}.
$$
按逆时针为正定向，Green 公式给顺时针轨道的 $\oint A=-\int_{\rm disk}dA=-\kappa\pi r_0^2$。于是 $\Delta\theta=\mu T/I_0+\kappa\pi r_0^2\pmod{2\pi}$。第一项即使形状不扫过面积也来自垂直角速度；第二项来自路径的有向面积，反转积分方向会改变其符号。

</div>

<div data-mb-solution="ch10-ex05-answer" data-mb-for="ch10-ex05">

**解 10.5。** $w=W_\mu(q,v)=\mu e^{-2q}$。正确的 $R_\mu=\dot q^2/2-\mu^2e^{-2q}/2$，因此 $\ddot q=+\mu^2e^{-2q}$。只代入 $L$ 则得 $\widetilde L=\dot q^2/2+\mu^2e^{-2q}/2$，其 Euler–Lagrange 方程反而是 $\ddot q=-\mu^2e^{-2q}$。原方程要求先保持 $w$ 不动求偏导，给 $\ddot q=e^{2q}w^2$；再代入固定动量速度，得到正号。除 $\mu=0$ 外，直接代入的结果连加速方向都错了。

</div>

## 第十一章

<div data-mb-solution="ch11-ex01-answer" data-mb-for="ch11-ex01">

**解 11.1。** $d(xy)=y\,dx+x\,dy$，故 $A_\beta=-y\,dx$。在 $(1,3)$，
$$
p_\beta\,dq=(5\,dx-dy)-2(3\,dx+dy)=-dx-3\,dy.
$$
从 $\alpha$ 侧得 $\xi=5\,dx-dy-2\,dy=5\,dx-3\,dy$；从 $\beta$ 侧减去 $2A_\beta=-6\,dx$ 也得 $5\,dx-3\,dy$。直接求导，$d(x\,dy)=dx\wedge dy$，$d(-y\,dx)=-dy\wedge dx=dx\wedge dy$，确为同一个 $F$。

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

**解 11.2。** $\Omega_\mu=dx\wedge d\xi_x+dy\wedge d\xi_y-6\,dx\wedge dy$。配对 $\partial_{\xi_x},\partial_{\xi_y}$ 给 $\dot x=\xi_x/2,\ \dot y=\xi_y/2$。配对 $\partial_x,\partial_y$ 分别给 $-\dot\xi_x+6\dot y=0$ 与 $-\dot\xi_y-6\dot x=0$，所以 $\dot\xi_x=3\xi_y,\ \dot\xi_y=-3\xi_x$。初始速度是 $(4,0)$，初始加速度是 $(0,-12)$，故形状轨迹向 $y$ 负方向弯。这个符号来自 $\Omega_\mu$ 中的 $-6\,dx\wedge dy$，不是在 $h$ 中另加一个位置势。

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

**解 11.3。** 球冠通量是 $\tfrac12\int_0^{u_0}\sin u\,du\int_0^{2\pi}d\phi=\pi(1-\cos u_0)$。外向定向下，北球冠边界沿 $\phi$ 增大方向，$\int A_N=\tfrac12(1-\cos u_0)2\pi$，与通量相等。取 $u_0=\pi/2$，北半球通量为 $\pi$；南半球直接从 $\pi/2$ 积到 $\pi$ 也为 $\pi$。南半球的边界方向与北半球相反，但积分的一形式是 $A_S=-d\phi/2$（在赤道上），所以其积分仍为 $\pi$。若有同一个全局势，两条边界贡献才会抵消；实际两图的环路势相差 $d\phi$，正向积分相差 $2\pi$。

</div>

<div data-mb-solution="ch11-ex04-answer" data-mb-for="ch11-ex04">

**解 11.4。** $A'_\beta-A'_\alpha=A_\beta-A_\alpha=-d\chi_{\beta\alpha}$，而 $F'=F+dC$。取 $T_{\mu C}(q,\xi)=(q,\xi+\mu C_q)$。它覆盖基底恒等，故 $T_{\mu C}^*\tau^*F=\tau^*F$，又 $T_{\mu C}^*\Omega_M=\Omega_M-\mu\tau^*dC$，两式相加给 $T_{\mu C}^*\Omega_\mu(F)=\Omega_\mu(F')$。反向平移是 $T_{-\mu C}$。球面上的 $\int dC=0$，所以 $\int F'=2\pi$ 不变；只要 $\mu\ne0$，拉回零截面仍给非零通量，约化形式仍不恰当。

</div>

<div data-mb-solution="ch11-ex05-answer" data-mb-for="ch11-ex05">

**解 11.5。** 展开 $(\Omega_M-\mu\tau^*F)^d$，其中二形式彼此交换。若某一项取了 $k\ge1$ 份曲率、$d-k$ 份标准辛形式，在局部坐标中每一份曲率有两个基底微分 $dq$，每一份标准项恰有一个。合计 $2k+d-k=d+k>d$ 个基底微分；只有 $d$ 个独立的 $dq^i$，故每个楔乘单项都因重复而为零。只剩 $(\Omega_M)^d$，除以 $d!$ 即得体积形式相同。体积相同不能推出辛形式等价：例 11.3 及 $\mu\ne0$ 时，标准形式恰当、约化形式不恰当；一个微分同胚不可能把二者联系起来。

</div>
