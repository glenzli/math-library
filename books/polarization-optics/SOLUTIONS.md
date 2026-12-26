# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 题解。** 轴的单位代表为 $\mathbf u=(1,-1)/\sqrt2$。点积为 $\mathbf a\cdot\mathbf u=-1/\sqrt2$，故由命题 1.1，
$$
P_L\mathbf a=\left(-\frac12,\frac12\right),\qquad
\mathbf a-P_L\mathbf a=\left(\frac32,\frac32\right).
$$
第二个向量与 $\mathbf v=(1,-1)$ 的点积是 $3/2-3/2=0$，所以它确实与轴垂直。入射、直行和被分出分量的长度平方依次是 $5$、$1/2$ 和 $9/2$。按第 1.1 节的强度公式，三者都乘同一系数 $\kappa$，所以直行占 $1/10$，旁路占 $9/10$，合计为全部入射强度。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 题解。** 水平入射可写成 $\mathbf a=(A,0)$，其中 $A\ne0$。用轴的单位代表 $(\cos\phi,\sin\phi)$ 计算，命题 1.1 给出投影长度 $|A\cos\phi|$。按第 1.1 节的标定，强度比是 $\cos^2\phi$。因此
$$
\cos^2\phi=\frac34\quad\Longleftrightarrow\quad
\cos\phi=\frac{\sqrt3}{2}\ \text{或}\ \cos\phi=-\frac{\sqrt3}{2}.
$$
余弦在 $[0^\circ,180^\circ)$ 上严格递减，所以恰有 $\phi=30^\circ$ 和 $\phi=150^\circ$ 两个解。这是两条不同的透光轴，同一个强度读数不能区分它们。

若入射非零而输出为零，则 $\cos\phi=0$，在给定范围内唯一的解是 $\phi=90^\circ$，即竖直轴。若入射本身为零，就不能用强度比。命题 1.1 给出任意轴对零振幅的投影都是零，所以零读数不约束透光轴。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 题解。** 若 $L=M$，两种次序做的是同一个投影两次，故末振幅相同。若 $L\perp M$，按命题 1.1，无论哪一片在先，其输出都在自己的轴内，因而在下一片上的投影为零。两种次序的末强度都为零。

现在设 $L\ne M$ 且 $L$ 与 $M$ 不正交。分别取单位向量 $\mathbf u\in L$、$\mathbf v\in M$，令 $c=\mathbf u\cdot\mathbf v$。两轴既不重合也不正交，由夹角公式知 $0<|c|<1$。取沿 $L$ 入射的振幅 $A\mathbf u$，其中 $A>0$。由命题 1.1，两种顺序的作用为
$$
\begin{aligned}
L\ \text{后接}\ M:\quad &A\mathbf u\ \longmapsto\ A\mathbf u\ \longmapsto\ Ac\mathbf v,\\
M\ \text{后接}\ L:\quad &A\mathbf u\ \longmapsto\ Ac\mathbf v\ \longmapsto\ Ac^2\mathbf u.
\end{aligned}
$$
所以末强度分别为 $\kappa A^2c^2$ 与 $\kappa A^2c^4$。因为 $0<c^2<1$，前者严格大于后者。这束入射光就能区分两种次序，也排除了其余情形下对所有入射振幅末强度都相同的可能。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 题解。** 写 $I_0=\kappa A^2$。首片保持振幅 $(A,0)$ 不变。中间一片取单位代表 $(\cos\phi,\sin\phi)$，由命题 1.1，其输出为 $A\cos\phi(\cos\phi,\sin\phi)$。末片只取竖直分量，所以
$$
\mathbf a_3=(0,A\cos\phi\sin\phi),\qquad
\frac{I_3}{I_0}=\cos^2\phi\sin^2\phi=\frac14\sin^2(2\phi).
$$
因此最大值是 $I_0/4$。在 $2\phi\in[0^\circ,360^\circ)$ 内，$\sin^2(2\phi)=1$ 当且仅当 $2\phi=90^\circ$ 或 $270^\circ$，对应 $\phi=45^\circ$ 或 $135^\circ$。全黑要求 $\sin(2\phi)=0$，在同一范围内对应 $2\phi=0^\circ$ 或 $180^\circ$，即 $\phi=0^\circ$ 或 $90^\circ$。

最大强度并不唯一确定实振幅：代入 $\phi=45^\circ$ 得 $(0,A/2)$，代入 $\phi=135^\circ$ 得 $(0,-A/2)$。两者的偏振方向都是竖直，强度相同，但在本章的相位约定下实振幅相反。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 题解。** 首片为水平轴，透过全部入射强度。此后共有 $n$ 次相邻轴之间的转向，每次夹角都是 $90^\circ/n$。改用弧度记 $x_n=\pi/(2n)$，命题 1.3 给出
$$
J_n=I_0\bigl(\cos^2 x_n\bigr)^n.
$$
例如 $n=1$ 时 $J_1=0$，$n=2$ 时 $J_2=I_0/4$，分别是第 1.5 节的两片和三片装置。

记 $q_n=\cos^2 x_n$，则 $0\le q_n\le1$。有限乘积的差可用几何和估计：
$$
0\le 1-\frac{J_n}{I_0}
=1-q_n^n
=(1-q_n)(1+q_n+\cdots+q_n^{n-1})
\le n\sin^2 x_n.
$$
对 $0\le x\le\pi/2$，有 $0\le\sin x=\int_0^x\cos t\,dt\le x$。于是
$$
0\le 1-\frac{J_n}{I_0}\le n x_n^2=\frac{\pi^2}{4n}\longrightarrow0.
$$
所以 $J_n\to I_0$。这不矛盾：固定 $n$ 后，每一步的强度因子都不超过 $1$。改变 $n$ 则是换了一整套装置，把同一个直角分成更小的转向。上面的估计说明，虽然转向次数增多，所有转向合计从直行光路中分走的比例却可以任意小。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 解。** 余弦和正弦的系数列矢量分别为 $(0,\sqrt3)^{\mathsf T}$ 和 $(1,1)^{\mathsf T}$。由命题 2.2，
$$
J=(i,\sqrt3+i)^{\mathsf T}.
$$
按定义 2.3，$A=1$，$B=2$。两分量的初相可分别取 $\pi/2$ 和 $\pi/6$，所以 $\delta=-\pi/3$（模 $2\pi$）。

乘以 $e^{-i\pi/2}=-i$ 得 $J'=(1,1-i\sqrt3)^{\mathsf T}$。在 $t=0$ 取实部，旧场是 $(0,\sqrt3)^{\mathsf T}$，新场是 $(1,1)^{\mathsf T}$，两者不同。但由命题 2.2，新场是旧场的 $\boldsymbol E(t+\pi/(2\omega))$，只把记录提前了四分之一个周期，因此轨迹和绕转方向都相同。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 解。** 振幅为 $A=|1-\lambda|$ 和 $B=|\lambda|$。当 $\lambda=0$ 时，只有 $x$ 分量，沿 $x$ 轴线偏振；当 $\lambda=1$ 时，只有 $y$ 分量，沿 $y$ 轴线偏振。这两种退化情形都由命题 2.5 判定，不给零分量指定相位。

其余情形，两分量都不为零，且 $\overline{J_x}J_y=i\lambda(1-\lambda)$ 是非零纯虚数，所以 $\delta=\pm\pi/2$。由命题 2.5，此时为圆恰在 $A=B$ 时。解 $(1-\lambda)^2=\lambda^2$ 得 $\lambda=1/2$。因此 $\lambda=1/2$ 为圆偏振，$\lambda\notin\{0,1/2,1\}$ 为非圆的椭圆偏振。

由命题 2.10，手性由 $\eta=\lambda(1-\lambda)$ 判定。它在 $0<\lambda<1$ 时为正，故左旋（包括 $\lambda=1/2$ 的圆）；在 $\lambda<0$ 或 $\lambda>1$ 时为负，故右旋。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 解。** 令 $u=x/2,\ v=y/3$。轨迹方程是 $u^2+v^2+uv=3/4$，配方可得
$$
(v+u/2)^2+\tfrac34u^2=\tfrac34.
$$
所以 $|u|\le1$，且 $u=\pm1$ 时分别取 $v=\mp1/2$，确实达到界限。原方程关于 $u,v$ 对称，故 $|v|$ 的最大值也是 $1$。因此两个分量的振幅是 $A=2,\ B=3$。

在 $t=0$，$x$ 正好达到正峰值，式 (2.2) 中可取 $\phi_x=0$，即 $\theta=\omega t$。由 $y(0)=-3/2$ 得 $\cos\delta=-1/2$，所以 $\delta=\pm2\pi/3$（模 $2\pi$）。再由式 (2.2) 求导，$\dot y(0)=3\omega\sin\delta$。题给 $\dot y(0)>0$，只留下 $\delta=2\pi/3$，故
$$
J=(2,3e^{2\pi i/3})^{\mathsf T}.
$$
其 $\eta=6\sin(2\pi/3)>0$，按命题 2.10 为左旋。

删去导数符号的条件后，还允许 $J=(2,3e^{-2\pi i/3})^{\mathsf T}$，它是右旋。两候选的 $\cos\delta$ 都是 $-1/2$，$\sin^2\delta$ 都是 $3/4$，代入命题 2.7 的式 (2.3) 都恰好给出题设轨迹，且在 $t=0$ 都经过指定点。因此这两个解都成立，也没有其他解。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 解。** 由式 (2.2)，轨迹是把单位圆经如下实线性变换所得的像：
$$
\begin{pmatrix}c\\s\end{pmatrix}
\longmapsto
\begin{pmatrix}
A&0\\
B\cos\delta&B\sin\delta
\end{pmatrix}
\begin{pmatrix}c\\s\end{pmatrix}.
$$
当 $\sin\delta\ne0$ 时，变换可逆。由命题 2.7 的消元关系，单位圆盘 $c^2+s^2\le1$ 映到椭圆及其内部。行列式是 $AB\sin\delta$，故单位圆盘的面积 $\pi$ 被乘以 $AB|\sin\delta|$。当 $\sin\delta=0$ 时，命题 2.5 给出线段，面积按题意为零，同一公式仍成立。因此
$$
S(\delta)=\pi AB|\sin\delta|.
$$
最大值为 $\pi AB$，恰在 $\delta=\pm\pi/2$ 时取得；最小值为零，恰在 $\delta=0$ 或 $\pi$ 时取得。相差均按模 $2\pi$ 理解。取得最大面积时，轨迹的两个半轴长仍是 $A,B$，由命题 2.5，只有 $A=B$ 才是圆。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 解。** 记 $\boldsymbol E_J$ 和 $\boldsymbol E_K$ 为在定义 2.1 下得到的实场。由式 (2.1)，
$$
\boldsymbol E_K(t)
=\operatorname{Re}(\overline J e^{-i\omega t})
=\operatorname{Re}\!\left(\overline{J e^{+i\omega t}}\right)
=\boldsymbol E_J(-t).
$$
一周期内两者走过同样的点，只是时间次序反过来。题设给出 $\eta\ne0$，所以轨迹非退化，且按命题 2.10 两者的手性相反。

对任意选定的透振轴，取沿轴的实单位矢量 $\boldsymbol a$。按题设采用的前章 1.2 理想投影模型，输出电场是 $(\boldsymbol a^{\mathsf T}\boldsymbol E(t))\boldsymbol a$。对 $K$，这个输出恰是 $J$ 的输出按时间倒放。由于实场以 $T=2\pi/\omega$ 为周期，$\boldsymbol E_J(-t)=\boldsymbol E_J(T-t)$；$t$ 取遍一个周期和 $T-t$ 取遍一个周期所得的峰值大小相同。这个等式对每个透振轴都成立，因此仅凭这些峰值不能区分两束光。

若把 $K$ 与正号的时间因子配用，则
$$
\operatorname{Re}(K e^{+i\omega t})
=\operatorname{Re}\!\left(\overline{J e^{-i\omega t}}\right)
=\boldsymbol E_J(t).
$$
这时不仅轨迹和手性相同，每一时刻的实电场也完全相同。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 题解。** 由定义 3.1，两窗内 $J_{xx}=4$、$J_{yy}=1$。对长度为 $L$、起点为零的窗，非对角元为
$$
J_{xy}=\frac{2}{L}\int_0^L e^{-2\pi i t/T}\,dt
=\frac{2}{L}\frac{e^{-2\pi i L/T}-1}{-2\pi i/T}.
$$
当 $L=T$ 时，$J_{xy}=0$，故 $J=\operatorname{diag}(4,1)$，Stokes 参数为 $(5,3,0,0)$。由命题 3.4，
$$
(H,V,D,C)=(4,1,5/2,5/2).
$$
由定义 3.9，$p=3/5$；由命题 3.6，秩为二。

当 $L=T/2$ 时，$J_{xy}=-4i/\pi$，所以
$$
J=\begin{pmatrix}4&-4i/\pi\\4i/\pi&1\end{pmatrix},
\qquad (S_0,S_1,S_2,S_3)=(5,3,0,8/\pi).
$$
于是 $(H,V,D,C)=(4,1,5/2,5/2+4/\pi)$，且 $p=\sqrt{9+64/\pi^2}/5$。由于 $\pi>2$，有 $9+64/\pi^2<25$，由命题 3.6 知秩仍为二。只有 $C$ 改变：完整一周的相对相位使交叉项平均为零，取半周则留下了虚部。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 题解。** 由命题 3.4，$S_0=5$、$S_1=3$、$S_3=2$。非零恒定 Jones 矢量给出的矩阵秩为一（命题 3.2），故由命题 3.6，
$$
S_2^2=5^2-3^2-2^2=12.
$$
所以 $S_2=\pm2\sqrt3$，相应地 $D=5/2\pm\sqrt3$。式 (3.2) 给出 $J_{xy}=\pm\sqrt3-i$。要求 $u_x$ 为正实数时，由 $|u_x|^2=4$ 得 $u_x=2$。再由 $u_x\overline{u_y}=J_{xy}$ 得到
$$
u=\begin{pmatrix}2\\(\pm\sqrt3+i)/2\end{pmatrix},
$$
其中正负号与 $D$ 中的一致。这两个矢量的第二分量都具有模方 $1$，其外积给出所需矩阵，故两个候选值都确实可实现。

若 $H=0$，定义 3.1 和命题 3.4 给出 $\langle |u_x|^2\rangle=0$。由命题 3.2 证明中的非负积分性质，$u_x=0$ 几乎处处。于是 $J=\operatorname{diag}(0,V)$，因 $V>0$ 而秩为一；由式 (3.3)、(3.4)，$D=C=V/2$。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 题解。** 取命题 3.6 中的正交单位特征向量 $v_+,v_-$ 及特征值 $\lambda_+\ge\lambda_-$。由命题 3.2，对任一单位向量 $a$，
$$
I(a)=\lambda_-+(\lambda_+-\lambda_-)|v_+^\dagger a|^2.
$$
因为 $|v_+^\dagger a|^2$ 在 $0$ 和 $1$ 之间，最大值为 $\lambda_+$，最小值为 $\lambda_-$。若两者不等，最大值恰在 $a$ 与 $v_+$ 相差一个单位模因子时取得，最小值恰在 $a$ 与 $v_-$ 相差一个单位模因子时取得。若两者相等，所有单位方向都同时取到最大、最小值。由命题 3.6 的特征值公式，
$$
\frac{\lambda_+-\lambda_-}{\lambda_++\lambda_-}=\frac{R}{S_0}=p.
$$

只用线检偏器时，由式 (3.3)，令 $r=\sqrt{S_1^2+S_2^2}$，则最大、最小读数为 $(S_0+r)/2$ 与 $(S_0-r)/2$。当 $r>0$，这是因为 $(\cos2\theta,\sin2\theta)$ 能分别与 $(S_1,S_2)$ 同向、反向；当 $r=0$，读数恒定，也符合公式。因此线检偏得到的比值是 $r/S_0$，它等于 $p$ 当且仅当 $S_3=0$。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 题解。** 用命题 3.6 的谱分解，写 $J=\lambda_+v_+v_+^\dagger+\lambda_-v_-v_-^\dagger$。因为秩为二，$\lambda_+,\lambda_-$ 都为正。给定实数 $\phi$，令
$$
w_\pm(\phi)=\sqrt{\lambda_+}\,v_+\ \pm e^{i\phi}\sqrt{\lambda_-}\,v_-.
$$
前半窗取 $w_+(\phi)$，后半窗取 $w_-(\phi)$。由正交性，两矢量的模方都是 $\lambda_++\lambda_-=S_0$。按定义 3.1 平均两个外积，交叉项符号相反，恰好抵消；留下的就是 $J$。

取 $\phi=0$ 和 $\phi=\pi/2$，便得到两条记录。任取两条记录各一个矢量，若它们共用 Jones 方向，则一个是另一个的复数倍。比较 $v_+$ 系数，倍数只能为 $1$；比较 $v_-$ 系数，一边的相位因子为 $\pm1$，另一边为 $\pm i$，不可能相等。因此两条记录不共用任何 Jones 方向。

若两个半窗的矢量正交且等强，把它们除以 $\sqrt{S_0}$ 便得到一组正交单位基。它们的外积平均必是 $(S_0/2)I_2$。反过来，若 $J=(S_0/2)I_2$，任取一组正交单位基，分别乘以 $\sqrt{S_0}$ 放入前后半窗即可。因此额外的正交要求恰好在 $J$ 对应 Poincaré 球心时可满足。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 题解。** 由定义 3.3 及其逆式，二阶 Hermite 矩阵构成四维实向量空间。由命题 3.2，$m$ 个固定通道给出的测量映射为
$$
J\longmapsto(a_1^\dagger Ja_1,\ldots,a_m^\dagger Ja_m)\in\mathbb R^m,
$$
它是实线性的。当 $m\le3$ 时，秩与零化度公式给出一个非零的核元素 $K$。单有核元素还不够，因为 $K$ 未必是可实现的相干矩阵。取 $M$ 为 $K$ 的两个实特征值的绝对值中较大的一个，则 $M>0$。选择 $0<\varepsilon<1/M$，矩阵
$$
J_\pm=I_2\pm\varepsilon K
$$
在 $K$ 的正交特征基下的全部特征值都为正。它们各自可由命题 3.6 实现，且均为秩二。它们相异，但其差属于测量映射的核，所以读数完全相同。

若已知总强度为 $P>0$，测 $H,D,C$ 三个通道即可：先算出 $V=P-H$，再用命题 3.4 重建。要证明两个通道不够，把测量映射限制到迹为零的 Hermite 矩阵空间。这个空间由 $S_0=0$ 切出，维数为三，因此两个通道仍有非零的核元素 $K$。以 $(P/2)I_2$ 为中心，取 $0<\varepsilon<P/(2M)$，其中 $M$ 仍为 $K$ 的最大特征值绝对值。两矩阵 $(P/2)I_2\pm\varepsilon K$ 都正定、迹都为 $P$，却给出相同读数。故已知总强度并不能把所需固定通道数减到两个。

</div>

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1 题解。** 根据定义 4.2，$U_{0,\pi/2}$ 保持第一分量，把第二分量乘以 $i$。因此
$$
u'=(2,-3)^T,\qquad J'=u'u'^\dagger=\begin{pmatrix}4&-6\\-6&9\end{pmatrix}.
$$
两个分量的相对相位是 $\pi$，公共时间因子下的电场沿 $(2,-3)^T$ 所在的直线振荡，所以输出为完全线偏振。由式 (3.2)，
$$
S_0'=13,\qquad \boldsymbol s'=\left(-\frac5{13},-\frac{12}{13},0\right).
$$
用第 4.3 节的归一化读数关系，得到
$$
\frac{I_{45}'}{S_0'}=\frac{1-12/13}{2}=\frac1{26},
\qquad
\frac{I_+'}{S_0'}=\frac12.
$$

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2 题解。** 略去不影响方向的公共复振幅，把入射列向量写成 $(\cos\alpha,\sin\alpha)^T$。定义 4.2 中的 $R_\theta^T$ 先把它写到波片轴坐标里，方向角变成 $\alpha-\theta$。接着 $D_\pi=\operatorname{diag}(1,-1)$ 将第二分量变号，所以在这组轴下，方向角变成 $-(\alpha-\theta)$。最后 $R_\theta$ 把向量换回实验室坐标，方向角加上 $\theta$。因此
$$
\alpha'\equiv 2\theta-\alpha\pmod{\pi}.
$$
代入题设的度数，$2\theta-12^\circ\equiv62^\circ\pmod{180^\circ}$，所以所有解为 $\theta=37^\circ+90^\circ k$，其中 $k\in\mathbb Z$。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3 题解。** 记 $\boldsymbol e_1,\boldsymbol e_2,\boldsymbol e_3$ 为 Stokes 空间的三个正坐标方向。由命题 4.3，$A$ 绕 $\boldsymbol e_1$ 转 $\pi/2$，而 $B$ 的轴是 $(\cos(\pi/2),\sin(\pi/2),0)=\boldsymbol e_2$，同样转 $\pi/2$。

先过 $A$，$r\boldsymbol e_3$ 变成 $-r\boldsymbol e_2$，它在 $B$ 的轴上，故再过 $B$ 不动。先过 $B$ 时，$r\boldsymbol e_3$ 变成 $r\boldsymbol e_1$，再过 $A$ 也不动。正负号来自右手约定：绕第一轴正转时第二轴朝第三轴转；绕第二轴正转时第三轴朝第一轴转。因此两种输出依次为
$$
(0,-r,0),\qquad (r,0,0).
$$
两次的总强度均为 $S_0$。按第 4.3 节的读数关系，横向归一化读数依次为 $1/2$ 和 $(1+r)/2$。两种顺序仅在 $r=0$ 时给出同一偏振状态，即球心。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4 题解。** 先记 $\rho=\sqrt{s_1^2+s_2^2}$。只用线偏振片时，由命题 4.4 和第三章练习 3.3 的线检偏极值，最小透射比例为 $(1-\rho)/2$，它为零当且仅当 $\rho=1$。由于 $\|\boldsymbol s\|\le1$，这恰要求入射态是赤道上的纯线偏振。

加波片后，总强度和 $\|\boldsymbol s\|$ 都不变，故任意输出 $\boldsymbol s'$ 都有 $\sqrt{(s_1')^2+(s_2')^2}\le\|\boldsymbol s\|$。同一线检偏极值公式给出透射比例的下界 $(1-\|\boldsymbol s\|)/2$。为达到它，在 $\rho>0$ 时取命题 4.3 的波片转轴 $\boldsymbol n_\theta=(s_1,s_2,0)/\rho$，在 $\rho=0$ 时任取一条赤道轴。把 $\boldsymbol s$ 分成沿轴与垂直于轴两项。前一项在赤道上并保持不动，后一项是第三轴上的向量，经直角转动后也落在赤道上。因此 $s_3'=0$，方向调到相应线检偏极小处即达到下界。

加波片能严格压得更暗当且仅当 $s_3\ne0$，并且能完全消光当且仅当入射态为纯态，即 $\|\boldsymbol s\|=1$。实际消光时没有可归一化的输出态。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5 题解。** 令 $M=T^\dagger T$。对于单位 Jones 输入 $p$，输出总强度为 $\|Tp\|^2=p^\dagger Mp$。横、竖两次测试先给出 $M_{xx}=M_{yy}=1$。由于 $M$ 是厄米矩阵，可写成
$$
M=\begin{pmatrix}1&z\\\overline z&1\end{pmatrix}.
$$
代入 $p_{45}=(1,1)^T/\sqrt2$ 与 $p_+=(1,i)^T/\sqrt2$，分别得到
$$
p_{45}^\dagger Mp_{45}=1+\operatorname{Re}z,\qquad
p_+^\dagger Mp_+=1-\operatorname{Im}z.
$$
两次读数都为 1，所以 $z=0$，即 $T^\dagger T=I_2$。按命题 4.1，这便保证了任意相干矩阵输入的总强度不变。

若省略正圆测试，只能推出 $\operatorname{Re}z=0$。例如取
$$
T=\begin{pmatrix}1&i/2\\0&\sqrt3/2\end{pmatrix}.
$$
此时 $T^\dagger T$ 的两个对角元均为 1，且 $z=i/2$。横、竖和 $45^\circ$ 的三个测试都通过，但正圆输入的输出强度是 $1/2$，所以这个 $T$ 并不幺正。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 题解。** 入射的 $S$ 为 $(4,2,2,2)^{\mathsf T}$。本题 $\bar\tau=1/2,d=1/2,c=\sqrt3/2$，故（5.2）给
$$
(S'_0,S'_1,S'_2,S'_3)=(5/2,2,\sqrt3/2,\sqrt3/2).
$$
归一化后 $\boldsymbol s'=(4/5,\sqrt3/5,\sqrt3/5)$，从而 $p'=\sqrt{22}/5$。另一方面，$\det J=3-|1-\mathrm i|^2=1$，$\det J'=\tau_x\tau_y\det J=3/16$。于是 $4\det J'/(S'_0)^2=3/25=1-(p')^2$。若直接用（5.4），输入 $p^2=3/4$、$s_1=1/2$，代入 $(1-1/4)(1-3/4)/(1+1/4)^2$ 同样得 $3/25$。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2 题解。** 因 $0<d<1$，对一切允许的非零输入都有 $1+d s_1>0$，且 $\sqrt{1-d^2}>0$。令（5.3）的三个输出坐标为零，依次得到 $s_1=-d$、$s_2=s_3=0$，因此归一化输入唯一。透射强度比为
$$
\bar\tau(1-d^2)=\frac{2\tau_x\tau_y}{\tau_x+\tau_y}.
$$
输入偏振度为 $d<1$，不是纯态。任意纯态也可从（5.4）看出在两轴都透光时仍得 $p'=1$，所以不能成为球心。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3 题解。** 计算
$$
T^\dagger T=\begin{pmatrix}5/8&3/8\\3/8&5/8\end{pmatrix}.
$$
它的特征向量 $2^{-1/2}(1,1)^{\mathsf T}$、$2^{-1/2}(1,-1)^{\mathsf T}$ 对应特征值 $1,1/4$。按（5.5），用这两个单位振幅的纯态分别取得最大、最小总强度透射率 $1$ 和 $1/4$；输入公共相位不影响结果。下界严格大于零，因此无论入射是纯态还是非纯态，只要有正强度，透射也有正强度。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 题解。** 互换主轴后，第二片的 Jones 矩阵是 $\operatorname{diag}(\sqrt{\tau_y},\sqrt{\tau_x})$。与第一片相乘得到 $\sqrt{\tau_x\tau_y}I_2$，故输出相干矩阵为 $\tau_x\tau_y J$，强度比为 $\tau_x\tau_y$，归一化状态完全不变。若不换轴，Jones 乘积是 $\operatorname{diag}(\tau_x,\tau_y)$，强度透射率变成 $\tau_x^2,\tau_y^2$。整体参数是
$$
d_{\mathrm{tot}}=\frac{\tau_x^2-\tau_y^2}{\tau_x^2+\tau_y^2}
=\frac{2d}{1+d^2}.
$$
因为 $0<d<1$，有 $2/(1+d^2)>1$，所以两片同轴时差别衰减更强。互换时恢复的是偏振态，不是把已损失的强度补回来。

</div>

<div data-mb-solution="ch05-ex05-answer" data-mb-for="ch05-ex05">

**练习 5.5 题解。** Stokes 坐标唯一确定 $J$，故对每个 $J\ge0$ 有 $T_1 J T_1^\dagger=T_2 J T_2^\dagger$。取 $C=T_2^{-1}T_1$，得 $CJC^\dagger=J$。令 $J=I_2$，可知 $C$ 幺正；用 $J=e_xe_x^\dagger$ 和 $J=e_ye_y^\dagger$，两个方向的投影必须保持，故 $C$ 为对角阵 $\operatorname{diag}(e^{\mathrm i a},e^{\mathrm i b})$。再用 $(e_x+e_y)/\sqrt2$ 的纯态，要求其方向不变，即 $e^{\mathrm i a}=e^{\mathrm i b}$。因此 $C=e^{\mathrm i a}I_2$，也就是 $T_1=e^{\mathrm i a}T_2$。反过来，公共相位在 $TJT^\dagger$ 中抵消，的确给同一个 Mueller 矩阵。

</div>

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**练习 6.1 题解。** 计算
$$
g=\frac34e^{\mathrm i\pi/3}+\frac14e^{-\mathrm i\pi/3}
=\frac12+\mathrm i\frac{\sqrt3}4 .
$$
由（6.4），$S'_2+\mathrm i S'_3=4g=2+\mathrm i\sqrt3$，且 $S'_0=4,S'_1=0$，故平均输出是 $(4,0,2,\sqrt3)^{\mathsf T}$，偏振度为 $\sqrt7/4$。两个分支都是幺正波片作用，单独测都给总强度 $4$；偏振度下降来自不同圆分量的加权抵消，不是丢光。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**练习 6.2 题解。** 均匀分布的半宽为 $\pi$，所以 $g=e^{\mathrm i\delta_c}\sin\pi/\pi=0$，与中心延迟无关。输出归一坐标为 $(3/5,0,0)$，偏振度为 $3/5$。对任意非零输入，输出总强度不变，且横向球坐标 $s_2,s_3$ 都变成零。故完全非偏振输出当且仅当入射 $s_1=0$；按定义 3.3，这等价于入射横、竖两检偏通道的强度相同。不管正圆方向的符号怎样命名，这一判据都不受影响。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**练习 6.3 题解。** 原矩阵为 $I_2/2$。恒等分支输出为 $I_2/2$，横向偏振片分支输出为 $e_xe_x^\dagger/2$。等权平均得
$$
J'=\tfrac12(I_2/2)+\tfrac12(e_xe_x^\dagger/2)
=\operatorname{diag}(1/2,1/4).
$$
所以 $S'_0=3/4$、$\boldsymbol s'=(1/3,0,0)$、$p'=1/3$。式（6.2）给的强度权重为 $1/2$ 和 $1/4$；第一个方向向量为零，第二个为 $(1,0,0)$，故平均后首坐标是 $(1/4)/(3/4)=1/3$。直接平均两个分支的偏振度会给 $1/2$，漏掉强度差异；一般来说，偏振向量方向不同还会影响平均后的长度。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**练习 6.4 题解。** 将第一组缩放代入（6.6），得到
$$
(w_0,w_1,w_2,w_3)=(7/20,7/20,1/4,1/20).
$$
它们非负且和为 $1$，因此可实现。对第二组，$w_3=(1-4/5-4/5+0)/4=-3/20$，故不能由这四个分支混合。另一方面，第二组的归一输出平方范数为 $(16/25)(s_1^2+s_2^2)\le\|\boldsymbol s\|^2\le1$，所以不会出球。不能由这四类分支实现的判据，本身不需要以出球为原因。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**练习 6.5 题解。** 前半窗原样透过，输出是 $e_xe_x^\dagger$；后半窗因 $B_2e_y=e_x$，输出仍为 $e_xe_x^\dagger$。所以实际平均输出为同样的单位强度横向纯态，偏振度为 $1$。整体入射矩阵却为 $(e_xe_x^\dagger+e_ye_y^\dagger)/2=I_2/2$。若把它当成每个分支的输入，则两种幺正操作都不改变 $I_2/2$，错误地得到完全非偏振的输出。式（6.1）要求每个分支的条件入射相干矩阵相同，此处第一分支只遇到横向光，第二分支只遇到竖向光；必须分别变换这两个条件矩阵再相加。

</div>

## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**练习 7.1 解答。** 按第五章的 $B_2,B_3$，
$$
P_{\mathbf n}=\frac12
\begin{pmatrix}
1&\sqrt3/2-i/2\\
\sqrt3/2+i/2&1
\end{pmatrix}.
$$
取 $a=(1,e^{i\pi/6})^{\mathsf T}/\sqrt2$。则 $a_x\overline{a_y}=e^{-i\pi/6}/2$，所以上三角元、下三角元及两个对角元都与 $P_{\mathbf n}$ 一致。读数是 $(S_0+(\sqrt3/2)S_2+(1/2)S_3)/2$。圆分量的系数为正，若用 $e^{-i\pi/6}$ 代替 $e^{i\pi/6}$，它的符号才会翻转。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**练习 7.2 解答。** 由 (7.2) 强度是三个方向对之和的平均，$(8+10+8)/3=26/3$；各分量为每对正读数减负读数，得到 $(26/3,4,-2,6)$。代入 $A\widehat S$，三个方向对上各自的两个残差 $y-A\widehat S$ 相同，依次为 $-1/3,2/3,-1/3$。因此残差平方和是 $2(1+4+1)/9=4/3$。$m=6$ 时 $A^{\mathsf T}A=\operatorname{diag}(3/2,1/2,1/2,1/2)$，协方差为 $\sigma^2\operatorname{diag}(2/3,2,2,2)$。这里残差并没有分摊到不同偏振分量上：每一对的差都被准确复现，分歧在于三个强度和。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**练习 7.3 解答。** 线检偏方向具有 $n_3=0$，故所有线检偏行都对 $S_3$ 没有贡献，秩至多为三。三个不同赤道点在 $(n_1,n_2)$ 平面上位于同一单位圆。不可能共线，因为一条直线与单位圆至多相交两点。因此三行 $(1,n_1,n_2)$ 线性独立：若它们共同消去某个非零系数向量，这三个点就会在同一条直线方程上。增加的正圆方向是 $(0,0,1)$，其测量行的第四分量非零，故独立于前三行，从而有秩四。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**练习 7.4 解答。** 若取等号，则 $N^{\mathsf T}\mathbf1=0$、$N^{\mathsf T}N=(4/3)I_3$。因此 $\sqrt{3/4}\,N$ 的三列是 $\mathbf1^\perp$ 的一个标准正交基，
$$
NN^{\mathsf T}=\tfrac43(I_4-\tfrac14\mathbf1\mathbf1^{\mathsf T}).
$$
不同方向的内积均为 $-1/3$，从而六条边长均为 $\sqrt{2+2/3}$，且方向的仿射张成是三维，故是正四面体。反过来，若四个单位方向形成正四面体，Gram 矩阵对角都是 $1$，非对角都是同一常数 $c<1$。它在 $\mathbf1^\perp$ 上的特征值均为 $1-c>0$，在 $\mathbf1$ 方向是 $1+3c$。因这些是三维向量，Gram 矩阵秩至多三，故 $c=-1/3$。于是 $N^{\mathsf T}\mathbf1=0$，$NN^{\mathsf T}$ 的三个非零特征值均为 $4/3$，因而 $N^{\mathsf T}N=(4/3)I_3$。由定理 7.1 取等。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**练习 7.5 解答。** 假设满足 (7.1)。令 $N$ 的第 $i$ 行为 $\mathbf n_i^{\mathsf T}$，则三列 $\sqrt{3/5}\,N$ 与列 $\mathbf1/\sqrt5$ 构成 $\mathbb R^5$ 中四个标准正交向量。再加一个单位向量 $u$ 补成标准正交基。由于每个 $\mathbf n_i$ 是单位向量，前四列在第 $i$ 行的平方和为 $3/5+1/5=4/5$。正交矩阵每行平方和等于 $1$，所以 $u_i^2=1/5$。然而 $u$ 与 $\mathbf1$ 正交，要求这五个 $\pm1/\sqrt5$ 的数相加为零；五是奇数，做不到。故不存在满足等号条件的五方向框架。

</div>

## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**练习 8.1 解答。** 此处 $r=4>a=2$，且两个度量都有 $\alpha a+\beta r>0$。若取权 $(3,1)$，由定理 8.1 得 $\tau=(6+4)/4=5/2$，投影为 $(5/2,(0,0,5/2)^{\mathsf T})$；取权 $(1,1)$，对应 $\tau=3$。用权 $(3,1)$ 比较，第一种损失 $3(1/2)^2+(3/2)^2=3$，第二种损失 $3(1)^2+1^2=4$。两种投影后强度都等于偏振向量长度且严格为正。对应矩阵的两个特征值是 $(t\pm\|\mathbf z\|_2)/2$，于是各有一个正特征值、一个零特征值，都是秩一。

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**练习 8.2 解答。** $r=2$ 且 $a=-1$。权 $(3,1)$ 时 $\alpha a+\beta r=-1<0$，投影为零；权 $(1,1)$ 时该和为 $1>0$，因此 $\tau=1/2$，得到 $(1/2,(1/2,0,0)^{\mathsf T})$。修正必须将负强度移入锥内，但是否应移动到零点取决于还要尽量保留多少偏振分量，以及其改动的代价。后一个解是非零的纯态，不是无光。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**练习 8.3 解答。** 固定强度后，允许的偏振向量组成闭球 $\|\mathbf z\|_2\le t_0$。由点积的 Cauchy–Schwarz 不等式，对于给定的长度，沿 $\mathbf b$ 的方向距离最小；最佳长度是 $\min(t_0,r)$，其中 $r=\|\mathbf b\|_2$。故 $r>0$ 时 $\mathbf z=\min(1,t_0/r)\mathbf b$，若 $r=0$ 则取零。若 $t_0=0$，闭球本来只有零，所以不需要除以 $r$。例题中取 $t_0=3$，只能得到 $(3,(0,0,3)^{\mathsf T})$；若允许强度一起变动，原四面体测量模型的最小二乘改为 $(13/4,(0,0,13/4)^{\mathsf T})$。两者的约束集合不同，不应要求其给同一个强度。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**练习 8.4 解答。** 记 $J(S)=\tfrac12\sum_{\ell=0}^3 S_\ell B_\ell$，由迹正交性可得
$$
\|J(S)-J(\widehat S)\|_F^2=\frac12\sum_{\ell=0}^3(S_\ell-\widehat S_\ell)^2 .
$$
因子 $1/2$ 不影响极小点，Stokes 的合法性恰对应正半定。对 $J(\widehat S)$ 作幺正对角化，Frobenius 距离保持。任何候选正半定矩阵的对角元都非负，而将其非对角项去掉保持正半定、且不增加到对角目标的平方距离。于是只需将目标的各实特征值单独投影到 $[0,\infty)$，即原特征值负则置零、非负不变。回到原基，特征向量不变。权 $3:1$ 时，强度轴额外加权，目标并非上式的同一倍数。例如练习 8.1 中欧氏投影的强度为 $3$，权 $3:1$ 的解为 $5/2$，所以不能用谱截断代替后者。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**练习 8.5 解答。** 对 $p$ 的变分不等式取竞争点 $q$，得 $\langle x-p,q-p\rangle_G\le0$；对 $q$ 的取竞争点 $p$，得 $\langle y-q,p-q\rangle_G\le0$。因此
$$
\langle x-y-(p-q),p-q\rangle_G
=\langle x-p,p-q\rangle_G-\langle y-q,p-q\rangle_G\ge0.
$$
重排给第一个不等式，第二个是 $G$ 内积下的 Cauchy–Schwarz。若 $p=q$，非扩张结论直接成立；否则除以 $\|p-q\|_G$ 得 $\|p-q\|_G\le\|x-y\|_G$。它是在同一个固定 $G$ 下，从两份原始 Stokes 估计到两份合法重建的稳定性；这里的 $x,y$ 不是直接的原始光强向量，也没有改变测量架再比较结果。

</div>


## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**9.1** 有 $a=1/\sqrt2$、$\boldsymbol b=\boldsymbol e_3/\sqrt2$，所以半角为 $\pi/4$，球上绕第三轴转 $\pi/2$。直接乘 Jones 向量，$\sigma_3(1,0)^T=(0,i)^T$，故 $Uu=(1,1)^T/\sqrt2$。其对角强度相等、非对角相关项为 $1/2$ 且为实数，归一化 Stokes 坐标为 $(0,1,0)$，即原来的 $\boldsymbol e_1$ 转到了 $\boldsymbol e_2$。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**9.2** 用（9.1）的矩阵关系，$AB=-\sigma_1\sigma_2=-i\sigma_3$，$BA=-\sigma_2\sigma_1=i\sigma_3$。两者相差负号，故都在 Stokes 球上给绕第三轴的半圈旋转。Jones 输出本身相差相位 $\pi$，而相干矩阵中的负号一左一右抵消。若与同一相干参照合束，交叉项可随相位差 $\pi$ 而变号；如果没有参照，仅靠选用不同检偏轴仍看不出这两个负号。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**9.3** 样品输出仍为单位范数，其归一化相干矩阵是 $Uuu^\dagger U^\dagger$，不依赖 $\phi$。但与同一个 $Uu$ 参照合束时，
$$
\|Uu+e^{i\phi}Uu\|^2=|1+e^{i\phi}|^2=2+2\cos\phi .
$$
例如 $\phi=0$ 时为 $4$，$\phi=\pi$ 时为零。这个结果是在与参照比较支路相位，不是在单束光中读出绝对相位。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**9.4** 取 $R=R_2(-\pi/2)R_1(-\pi/2)$。右边先把 $\boldsymbol e_1,\boldsymbol e_2,\boldsymbol e_3$ 分别送到 $\boldsymbol e_1,-\boldsymbol e_3,\boldsymbol e_2$；左边再把它们送到 $\boldsymbol e_3,\boldsymbol e_1,\boldsymbol e_2$，正合要求。光束要先过轴角 $0$、延迟 $-\pi/2$ 的波片，再过轴角 $\pi/4$、延迟 $-\pi/2$ 的波片。若延迟按非负角度表示，两处都可用 $3\pi/2$ 来实现相同球旋转。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**9.5** $|\boldsymbol b|=\sqrt3/2$，故轴为 $(1,1,1)/\sqrt3$，角度 $2\pi/3$。对 $\boldsymbol e_1$，式（9.3）的三项分别是 $-\boldsymbol e_1/2,\ (1,1,1)/2,\ (0,1,-1)/2$，相加为 $\boldsymbol e_2$；循环换标得到 $\boldsymbol e_2\mapsto\boldsymbol e_3,\ \boldsymbol e_3\mapsto\boldsymbol e_1$。整体变号使 $U$ 变成 $-U$，而（9.3）的三项都不变；每个 Jones 输出变号，球上的旋转不变。

</div>

## 第十章

<div data-mb-solution="ch10-ex01-answer" data-mb-for="ch10-ex01">

**10.1** 第一对正交，$\langle u_1,u_2\rangle=0$，所以 $B_{123}=0$，没法对它定义辐角。依次投影时，只要经过这对正交偏振的直接投影就会被消光。输出绝对值为零时，所有候选相位乘零都给同一个结果，不能把这个情形特殊规定成零相移并据此解释干涉。

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

**10.2** $u_1$ 给纯横偏振，即 $\boldsymbol e_1$；$u_2$ 的相关项为实数 $1/2$，给 $\boldsymbol e_2$；$u_3 u_3^\dagger$ 的 $xy$ 项为 $-i/2$，由第三章的符号给 $\boldsymbol e_3$。直接算
$$
B_{123}=\frac1{\sqrt2}\cdot\frac{1+i}{2}\cdot\frac1{\sqrt2}
=\frac{1+i}{4}.
$$
闭链相位为 $\pi/4$。实际投影 $1\to2\to3\to1$ 的振幅乘积为 $(1-i)/4$，而反向路径为 $(1+i)/4$。两者强度一样，复相位相反。

</div>

<div data-mb-solution="ch10-ex03-answer" data-mb-for="ch10-ex03">

**10.3** 三个向量在同一个过球心的平面里，标量三重积为零，任意两者内积为 $\cos(2\pi/3)=-1/2$。故（10.1）给 $B_{123}=(1-3/2)/4=-1/8$，相位为 $\pi$ 模 $2\pi$。每对重叠的模为 $\sqrt{(1-1/2)/2}=1/2$，乘积模正是 $1/8$，但相位相加不是模的乘积。按这个路径取最短大圆边会在赤道上绕一圈，球冠面积为 $2\pi$；其半面积也给 $\pi$。

</div>

<div data-mb-solution="ch10-ex04-answer" data-mb-for="ch10-ex04">

**10.4** 在这条纬线上，连接一形式为 $\sin^2(\pi/6)d\varphi=\tfrac14 d\varphi$，积分是 $\pi/2$。同样，$\theta\le\pi/3$ 的球冠面积为 $2\pi(1-\cos(\pi/3))=\pi$，取一半得 $\pi/2$。在沿途换成 $v=e^{-i\varphi}u$ 后，
$$
\frac1i v^\dagger dv=\frac1i u^\dagger du-d\varphi,
$$
故闭路积分减去 $2\pi$，而该相位因子在首末相同，模 $2\pi$ 的相位不变。这样选的代表只需在路径上光滑，不要求延伸到球冠顶点。

</div>

<div data-mb-solution="ch10-ex05-answer" data-mb-for="ch10-ex05">

**10.5** 对 $1\to2\to3\to1$，样品复振幅 $A=(1-i)/4$；反向 $A'=(1+i)/4$。两者都有 $|A|^2=1/8$，但用同一个参照 $e^{i\pi/2}u_1$ 时，交叉项是 $2\operatorname{Re}(-iA)$，对两个方向分别是 $-1/2,+1/2$。故总强度分别是 $5/8,13/8$。不合束时，样品自己的相干矩阵在两种情形都为 $(1/8)u_1u_1^\dagger$，其强度和偏振读数均相同，不能据此分辨路径方向。

</div>

## 第十一章

<div data-mb-solution="ch11-ex01-answer" data-mb-for="ch11-ex01">

**1.** 恒等作用由 $K=I_2$ 实现，所以 $C=v(I_2)v(I_2)^\dagger$，秩一。完全去偏振作用对 $E_{ij}$ 的输出为 $\delta_{ij}I_2/2$，因此 $C=I_4/2$，秩四。由最小秩公式，分别需一个和四个非零 Jones 分支。

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

**2.** $v(K)=e_0\otimes e_0$，所以 $C=(e_0\otimes e_0)(e_0\otimes e_0)^\dagger$，输出偏迹为 $e_0e_0^\dagger=\operatorname{diag}(1,0)$。它小于等于而不等于单位矩阵，故整体强度不增但不是对所有入射都守恒。取 $J=e_0e_0^\dagger$，有 $\Phi(J)=J$；改用 $e_1e_1^\dagger$，则输出为零。

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

**3.** $v(I_2)=e_0\otimes e_0+e_1\otimes e_1$、$v(Z)=e_0\otimes e_0-e_1\otimes e_1$，两向量正交且平方范数都是二。所以在这两个单位方向上的特征值是 $2p,2(1-p)$，另外两个方向为零。当 $0<p<1$ 时最少需两个；任一个端点只需一个。两分支的 $K^\dagger K$ 分别是 $pI_2$ 与 $(1-p)I_2$，故都用同一个总强度守恒公式。

</div>

<div data-mb-solution="ch11-ex04-answer" data-mb-for="ch11-ex04">

**4.** 对称子空间的基可取 $e_0\otimes e_0$、$e_1\otimes e_1$、$e_0\otimes e_1+e_1\otimes e_0$，皆有特征值一。其余反对称方向 $e_0\otimes e_1-e_1\otimes e_0$ 有特征值负一。偏迹 $\sum_{ij}E_{ij}\operatorname{tr}(E_{ji})=I_2$，但负特征值排除了半正定性；即使守强度，这也不是 Jones 混合。

</div>

<div data-mb-solution="ch11-ex05-answer" data-mb-for="ch11-ex05">

**5.** $C=I_2\otimes\rho$，故最少分支数是 $2\operatorname{rank}\rho$。若 $\rho=\sum_\ell p_\ell v_\ell v_\ell^\dagger$，只保留 $p_\ell>0$，取
$$
K_{\ell i}=\sqrt{p_\ell}\,v_\ell e_i^\dagger,\qquad i=0,1.
$$
则对 $i$ 求和得到 $p_\ell v_\ell v_\ell^\dagger\,\operatorname{tr}(X)$，对 $\ell$ 求和给所需作用。这组矩阵恰用最少分支数；总强度也由 $\operatorname{tr}\rho=1$ 保持。

</div>

## 第十二章

<div data-mb-solution="ch12-ex01-answer" data-mb-for="ch12-ex01">

**1.** 基 $B_0,B_1,B_2$ 都是实对称，$B_3^{\mathsf T}=-B_3$，所以第一张表就是转置作用。定理式给 $C=\tfrac12\sum_\nu B_\nu\otimes B_\nu$，直接按矩阵单位也得交换矩阵。第二张表满足 $\Phi(B_1)=B_3$，其余基送零，所以 $\Phi(E_{00})=B_3/2$、$\Phi(E_{11})=-B_3/2$、两非对角矩阵单位送零。因此 $C=B_1^{\mathsf T}\otimes B_3/2$；若把转置错误放在输出侧，就会得到相反符号。

</div>

<div data-mb-solution="ch12-ex02-answer" data-mb-for="ch12-ex02">

**2.** 两张 Mueller 表是 $I_4$ 与 $\operatorname{diag}(1,0,0,0)$，平方差为 $3$。协方差分别为 $v(I_2)v(I_2)^\dagger=2P$（$P$ 为该向量方向的正交投影）与 $I_4/2$；差的特征值是 $3/2,-1/2,-1/2,-1/2$，平方和也为 $3$。两个距离都是 $\sqrt3$。

</div>

<div data-mb-solution="ch12-ex03-answer" data-mb-for="ch12-ex03">

**3.** 在交换矩阵本征基中，去掉候选 $C$ 的非对角不改变迹、保留半正定性并减少误差。令反对称方向的对角值为 $y\ge0$，则三个对称方向的非负对角量之和是 $2-y$；最小二乘使它们都等于 $(2-y)/3$。于是平方误差为 $(1+y)^2/3+(1+y)^2$，在 $y=0$ 取最小值 $4/3$。所以 $C=(2/3)P_{\mathrm{sym}}$；因其输出偏迹为 $(2/3)(3I_2/2)=I_2$，在更强的强度条件下仍是最近矩阵。

</div>

<div data-mb-solution="ch12-ex04-answer" data-mb-for="ch12-ex04">

**4.** 同样可只看非负对角向量 $x$ 且和为二；候选 $x_*=(1.4,0.6,0,0)$。对任意可行 $x$，
$$
(x_*-h)\cdot(x-x_*)=0.6x_3+0.2x_4\ge0,
$$
此式用前两项合计为 $2-x_3-x_4$ 得到。将 $\|x-h\|^2$ 以 $x_*$ 展开就证明 $x_*$ 唯一最近。先裁零给 $(1.6,0.8,0,0)$，再统一乘 $2/2.4$ 给 $(4/3,2/3,0,0)$，并不相同。

</div>

<div data-mb-solution="ch12-ex05-answer" data-mb-for="ch12-ex05">

**5.** 原输出偏迹为 $\operatorname{diag}(2,0)$，仿射投影给 $\operatorname{diag}(1.5,-0.5,0.5,0.5)$，并非半正定。对联合投影，删掉矩阵的全部非对角项保持半正定性、仍满足偏迹等式，且不增误差。因此只需两组非负对角元各和为一。第一组距 $(2,0)$ 最近的是 $(1,0)$，第二组距 $(0,0)$ 最近的是 $(1/2,1/2)$。故联合最近矩阵是 $\operatorname{diag}(1,0,1/2,1/2)$。严格凸性保证唯一。

</div>


## 第十三章

<div data-mb-solution="ch13-ex01-answer" data-mb-for="ch13-ex01">

**解。** 此时 $p_0=(1+3\lambda)/4$，另外三个均为 $(1-\lambda)/4$。所以区间为 $[-1/3,1]$；左端只有三个后者为正，最少三支；右端只有恒等分支，最少一支；$\lambda=0$ 时四个权重均为 $1/4$，最少四支。

</div>

<div data-mb-solution="ch13-ex02-answer" data-mb-for="ch13-ex02">

**解。** 四个系数依次是 $3/8,3/8,1/4,0$，需要前三种分支且最少三支。若加固定无损器件后能只用两支，把两端逆器件乘回两支亦能实现原对角段，与其协方差秩三矛盾。

</div>

<div data-mb-solution="ch13-ex03-answer" data-mb-for="ch13-ex03">

**解。** 欧氏算子范数等于 $9/10$，所以它压缩球，不会给出球外输出。然而 $p_3=(1-9/10-9/10+0)/4=-1/5$，向量 $v(\sigma_3)/\sqrt2$ 上的协方差特征值为 $2p_3=-2/5$。逐个输入检查只要求每个结果是相干矩阵，不能给出同一组 Jones 分支的正性。

</div>

<div data-mb-solution="ch13-ex04-answer" data-mb-for="ch13-ex04">

**解。** $p_0,p_3\ge0$ 等价于 $1+\lambda_3$ 同时不小于 $\lambda_1+\lambda_2$ 和其相反数。$p_1,p_2\ge0$ 同理给第二条。若前两项同为 $a$，两条件便是 $\lambda_3\ge2a-1$ 和 $\lambda_3\le1$；当 $0\le a\le1$ 时允许区间正是 $[2a-1,1]$，当 $a>1$ 时没有解。

</div>

<div data-mb-solution="ch13-ex05-answer" data-mb-for="ch13-ex05">

**解。** 一支时对角段恰有一个 $p_j=1$，所以它是恒等或绕某轴半转，都是旋转；加两端旋转后仍保向。反过来，任意三维保向旋转都由一个幺正 Jones 矩阵提升。三条奇异值都为一只说明正交，尚可能是行列式负一的反射；反射不满足一支条件，实际上也不可能是本章意义的无损混合：若是混合，其三个轴长都为一，该点只能是四面体的某个顶点，从而本来就保向。

</div>


## 第十四章

<div data-mb-solution="ch14-ex01-answer" data-mb-for="ch14-ex01">

**解。** 三个 $\nu_j$ 都是 $\gamma/4$。记 $q=e^{-\gamma t}$，由第十三章代入三项皆为 $q$，得 $p_0=(1+3q)/4$、$p_1=p_2=p_3=(1-q)/4$。在零厚度只有恒等分支，任何有限正厚度四种权重都为正。

</div>

<div data-mb-solution="ch14-ex02-answer" data-mb-for="ch14-ex02">

**解。** $\gamma_1=0$ 时，三角不等式给 $\gamma_2\le\gamma_3$ 及 $\gamma_3\le\gamma_2$，故同为某个 $g\ge0$。给 $\nu_1=g/2,\nu_2=\nu_3=0$ 即可。若 $g=0$ 无需半转；若 $g>0$，不用任何半转只会是恒等，而第一轴的单种半转已足够。

</div>

<div data-mb-solution="ch14-ex03-answer" data-mb-for="ch14-ex03">

**解。** 将三项写为 $(5,11,12)/20$，公式给四个分子为 $48,2,14,16$，公母 $80$，即 $3/5,1/40,7/40,1/5$。四面体测试只约束这一端点的四个数。若沿固定轴连续叠层，第一种非恒等分支的初始厚度导数是
$$
\nu_1=\frac1{4t_0}\log\frac{\ell_1}{\ell_2\ell_3}
     =\frac1{4t_0}\log\frac{25}{33}<0,
$$
导致足够薄的层需要负权重。端点三项不同，推论保证其他轴选择亦无法给所要求的均匀半群。

</div>

<div data-mb-solution="ch14-ex04-answer" data-mb-for="ch14-ex04">

**解。** 三个乘积分别是 $21/50,12/25,14/25$，分别不超过 $4/5,7/10,3/5$，所以可实现。半厚度对角值为 $(\sqrt{4/5},\sqrt{7/10},\sqrt{3/5})$。例如 $\nu_1=\frac14\log[(4/5)/(21/50)]=\frac14\log(40/21)$，其余两项按循环置换得到。

</div>

<div data-mb-solution="ch14-ex05-answer" data-mb-for="ch14-ex05">

**解。** 全为零时是恒等，分支数一。恰有一个 $\nu_j>0$ 时，其因子的两个系数均严格正，故分支数二。若至少有两个正速率，各选相应的两种轴 $j,k$，其因子乘积分别以正权重包含 $\mathrm{Id},\mathcal C_j,\mathcal C_k,\mathcal C_j\mathcal C_k$；最后一项等于第三轴的半转共轭，矩阵公共相位不影响共轭。若再乘第三因子，其恒等项权重严格正，四种分支仍全有正权重。第十三章的秩判据说明此时最少四支。

</div>

## 第十五章

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

$d=(2,3,4)$ 三个主值均非负，且最大值 $4$ 不超过 $2+3=5$，所以生成元允许任意给定的 $\omega$。由 $\nu_i=(\operatorname{tr}D-2d_i)/4$ 得三速率为 $5/4,3/4,1/4$。在前两坐标上，$\Omega$ 的块为 $\bigl(\begin{smallmatrix}0&-\omega\\\omega&0\end{smallmatrix}\bigr)$，而 $D$ 的块为 $\operatorname{diag}(2,3)$，直接相乘相减得
$$
 [\Omega,D]_{\{1,2\}}=\begin{pmatrix}0&-\omega\\-\omega&0\end{pmatrix}.
$$
因此这两个部分不交换，不能只按长期独立的两次作用来理解总指数。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

因为 $\Omega=0$，每个 $e^{-tD}$ 的对角是 $(e^{-t},e^{-t},e^{-3t})$，三值绝对值均不超过一，所以是单位球的收缩。可第十四章的必要条件在第三项要求 $e^{-3t}\ge e^{-t}e^{-t}=e^{-2t}$；对任何 $t>0$ 都不成立。这正对应速率 $3>1+1$，故「不放大 Stokes 模长」比「是无损旋转的合法混合」弱。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

$D$ 在轴 $n$ 上主值为零，在垂面上为 $d$，故 $(\operatorname{tr}D/2)I-D=d\,nn^{\mathsf T}$，秩为一。式 (15.1) 给绕 $n$ 的半转速率为 $d/2$，一个轴就足够。$\Omega$ 保持轴和垂面，并只在垂面上转动，而 $D$ 在这两个子空间上分别为标量，因此二者交换，在任意厚度都可直接写 $e^{t(\Omega-D)}=e^{t\Omega}e^{-tD}$。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

迹为 $6$，故矩阵 $(\operatorname{tr}D/2)I-D$ 的主值为 $(2,1,0)$，秩为 $2$。由于每根轴只贡献 (15.1) 中的一个秩一项，少于两个轴必不够。沿前两主轴取 $\nu_1=1$、$\nu_2=1/2$，第三轴取零。此时 (15.1) 的各对角恰为 $2,1,0$，所以这两根轴实现了最小数目。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

将 $P^n-Q^n$ 展成 $\sum_{k=0}^{n-1} P^{n-1-k}(P-Q)Q^k$；相邻两项望远镜相消，这个恒等式不要求 $P$ 与 $Q$ 交换。在题设下 $\|P_h\|,\|Q_h\|\le1$，故每项范数不超过 $Ch^2$，总和不超过 $nCh^2=Ct^2/n$。若 $\Omega$ 与 $D$ 交换，两个指数直接可合并，所以 $P_h=Q_h$ 且误差恒为零。

</div>

## 第十六章

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

$\det T=(e^{-1/5})^3=e^{-3/5}$，因此 $\gamma=-\frac13\log\det T=1/5$。归一后是绕第三轴转 $\pi/3$ 的旋转，全部转速由 (16.2) 得 $\omega=\pi/3+2\pi k$（$k$ 整数）。限制 $|\omega|<\pi$ 后，只有 $k=0$ 合格，转速是 $\pi/3$。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

厚度 $2,3$ 上相同，要求 $2\Delta\omega$ 和 $3\Delta\omega$ 都属于 $2\pi\mathbb Z$。二者相减知 $\Delta\omega\in2\pi\mathbb Z$，反之该条件也足够，因此最小正差是 $2\pi$。厚度 $2$ 与 $2\sqrt2$ 的比例无理，按定理 16.3 不能有非零差值。也可直接看若两相位都是整数圈，两个非零圈数之比就等于厚度比，产生矛盾。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

三值正且互异。较小值刚好有 $\lambda_1=21/50=(3/5)(7/10)=\lambda_2\lambda_3$；另外两条乘积不等式严格成立。因此正交对角观测可以连续实现。令 $d_i=-\log\lambda_i$，则 $d_1=d_2+d_3>0$，于是 $\nu_1=(d_2+d_3-d_1)/4=0$，而 $\nu_2=d_3/2>0,\ \nu_3=d_2/2>0$。注意「第一轴半转速率为零」不等于「第一轴不退偏」；第一轴的分量可被别的轴的半转衰减。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

矩阵仍上三角，特征值依然是 $-1,-2,-5/2$，任一给定厚度的指数特征值也没变。新的对称衰减矩阵的前两坐标对角为 $1,2$，两非对角为 $-1$，主值是 $(3\pm\sqrt5)/2$，第三主值仍为 $5/2$。三主值都为正，最大值 $(3+\sqrt5)/2<11/4=\operatorname{tr}D/2$，判据通过。例 16.2 与此题的候选有同样的谱，生成元判定却相反；困难在于非正交特征向量下的对称部分，不只是取三个特征值的对数。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

取转速 $2\pi k$，第一片固定是恒等；第二片的旋转角是 $2\pi k\sqrt2$。对任意大整数 $M$，把 $0,\sqrt2,\ldots,M\sqrt2$ 的小数部分放入 $M$ 等分小区间，至少两项落在同一小区间，故某个非零整数 $k$ 使 $k\sqrt2$ 到整数的距离至多 $1/M$。因为 $\sqrt2$ 无理，任何固定有限集合的非零 $k$ 都有严格正的最小距离，所以找到的合格 $|k|$ 可任意大。第二片矩阵与恒等的范数之差不超过对应的小转角绝对值，即 $2\pi/M$。没有一个非零 $k$ 使第二片恰好相等，因此这是带任意小误差时的不稳定，不是精确唯一性的反例。

</div>

## 第十七章　从 Mueller 矩阵剥离二向衰减

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

这里 $c=4/5$，$L_d=\operatorname{diag}(4/5,1,4/5)$。因此
$$
D(d)=
\begin{pmatrix}
1&0&3/5&0\\
0&4/5&0&0\\
3/5&0&1&0\\
0&0&0&4/5
\end{pmatrix}.
$$
对 $S=(5,0,-3,0)^{\mathsf T}$，直接作用得 $D(d)S=(16/5,0,0,0)^{\mathsf T}$。由 $1-\lVert d\rVert^2=16/25$，逆矩阵是 $25D(-d)/16$，给出
$$
D(d)^{-1}S=(85/8,0,-75/8,0)^{\mathsf T}.
$$
用原矩阵乘回，第一坐标为 $85/8-(3/5)(75/8)=5$，第三坐标为 $(3/5)(85/8)-75/8=-3$，其余为零，确实回到 $S$。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

由 $\widetilde M=N D(d)$ 得 $p=(3/10,1/4,0)^{\mathsf T}$，以及
$$
m=q d^{\mathsf T}+\tfrac12 L_d
=\begin{pmatrix}1/2&0&0\\3/20&2/5&0\\0&0&2/5\end{pmatrix}.
$$
这给出 $md=(3/10,9/100,0)^{\mathsf T}$，所以 $p-md=(0,4/25,0)^{\mathsf T}$。又有
$$
m-pd^{\mathsf T}=\operatorname{diag}(8/25,2/5,2/5),\qquad
(m-pd^{\mathsf T})L_d=(8/25)I_3.
$$
两个结果分别除以 $1-\lVert d\rVert^2=16/25$，得到 $p_{\mathrm{res}}=(0,1/4,0)^{\mathsf T}$ 和 $T=I_3/2$。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

不能透出非零光。因为 $2\mu=\operatorname{tr}(\sum_a K_a^\dagger K_a)=\sum_a\operatorname{tr}(K_a^\dagger K_a)$，右端是各矩阵元素的模平方和。它一旦是零，所有分支都为零，故所有输入的输出都为零。

任意实矩阵则未必如此。例如把 $(S_0,S_1,S_2,S_3)$ 送到 $(S_1,0,0,0)$，其 $00$ 元为零，但当输入有 $S_1>0$ 时输出总强度为正；换成相反的输入偏振方向就得到负强度，这正暴露了它不满足物理假设。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

首行告诉我们 $S'_0=\mu(S_0+S_1)$。在 Stokes 锥中，$S_1=-S_0$ 时必有 $S_2=S_3=0$，因为 $\lVert\boldsymbol S\rVert^2\le S_0^2$；反过来这些条件也确实使输出强度为零。因此全部无输出输入为射线 $(S_0,-S_0,0,0)^{\mathsf T}$，$S_0\ge0$。这也包括零输入。

对于任意两个透光输入，由（17.5）输出分别是正实数倍的同一个 $\rho$，强度读数可以不同。各自除以自己的总强度后，都还原到 $\rho$，所以归一化 Stokes 向量不会因输入不同而改变。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

若 $0<\delta<1$，取坐标把第一空间轴对准 $d$。在该空间轴与强度坐标组成的二维平面里，$D(d)$ 的矩阵为 $\begin{pmatrix}1&\delta\\\delta&1\end{pmatrix}$，特征值是 $1+\delta,1-\delta$；其余两个特征值是 $c=\sqrt{(1+\delta)(1-\delta)}$，位于两者之间。矩阵对称正定，故欧氏谱条件数就是
$$
\kappa_2(D(d))=\frac{1+\delta}{1-\delta}.
$$
$d=0$ 时矩阵是恒等，这一式仍给 $1$。另外两个给定数值为 $4$ 和 $199$。接近 $\delta=1$ 时，弱轴方向的逆倍率 $1/(1-\delta)$ 很大，逆乘会放大测量误差在这一方向上的分量；因子可逆不等于求出的剩余项可靠。

</div>

## 第十八章　退偏与相位延迟的带符号极分解

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

$TT^{\mathsf T}=\operatorname{diag}(1/4,1/4,1/16)$，$\det T=1/16>0$。由正定平方根得
$$
P=\operatorname{diag}(1/2,1/2,1/4),\qquad
R=\begin{pmatrix}0&-1&0\\1&0&0\\0&0&1\end{pmatrix}.
$$
它把第一轴的正向转到第二轴的正向，是绕第三轴右手转 $\pi/2$。为实现 $P$，按 $9/16,3/16,3/16,1/16$ 依次混合恒等及绕第一、第二、第三轴的半周转动。三个坐标上的有符号权重和分别为
$$
(9+3-3-1)/16=1/2,\quad
(9-3+3-1)/16=1/2,\quad
(9-3-3+1)/16=1/4.
$$
这与 $P$ 完全相同，且四个权重都非负、和为 $1$。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

在第 $j$ 轴上的有符号均值为 $2w_j-1$，因为只有绕本轴转的分支给正号。代入权重得
$$
T=\operatorname{diag}(-1/5,-3/10,-1/2).
$$
它的行列式为负，正平方根是 $\operatorname{diag}(1/5,3/10,1/2)$，所以按约定 $P=T,R=I_3$。若正定矩阵 $P_+$ 与 $R_+\in SO(3)$ 相乘，则行列式为 $\det(P_+)\det(R_+)=\det(P_+)>0$，不可能等于此 $T$。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

$TT^{\mathsf T}=\operatorname{diag}(1/4,1/4,0)$，所以 $P=\operatorname{diag}(1/2,1/2,0)$。$PR=T$ 要求 $R$ 的前两行是 $(0,1,0)$ 和 $(1,0,0)$。第三行必须与二者都正交且为单位向量，因此只有 $(0,0,\pm1)$ 两种候选。前两行互换了第一、第二轴，带一个负行列式；要令整个矩阵保取向，第三行应选负号：
$$
R=\begin{pmatrix}0&1&0\\1&0&0\\0&0&-1\end{pmatrix}.
$$
$T$ 的第三列本来全为零，无法从该列的信号直接读出第三轴的负号，负号来自已确定的两方向和 $\det R=1$ 的约束。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

$P=(TT^{\mathsf T})^{1/2}=\operatorname{diag}(0,0,1)$。对任意实数 $\theta$，取
$$
R_\theta=\begin{pmatrix}
\cos\theta&-\sin\theta&0\\
\sin\theta&\cos\theta&0\\
0&0&1
\end{pmatrix}.
$$
$P R_\theta$ 抹掉了前两行，只保留第三行 $(0,0,1)$，因而恒等于 $T$。反向地，若 $PR=T$ 且 $R\in SO(3)$，其第三行只能是 $(0,0,1)$，正交性与行列式为 $1$ 迫使左上二维块是平面旋转，故这正好给出全部歧义。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

先令原态通过旋转 $R$，再取一半此态、一半偏振向量为 $e_1/2$ 的固定态。加权作用为
$$
\boldsymbol s\longmapsto \tfrac12 R\boldsymbol s
+\tfrac12(e_1/2)=q+T\boldsymbol s .
$$
旋转由幺正 Jones 作用实现，固定态替换也有第十一章给出的分支，并且两个作用都保持强度，所以该混合合法。由于 $T=R/2$，正定平方根是 $P=I_3/2$。对于无偏振球心，先延迟后退偏给出 $q=e_1/4$；先退偏后延迟则给出 $Rq=e_2/4$。两者只在强度上相同，输出偏振方向不同。

</div>

## 第十九章

<div data-mb-solution="ch19-ex01-answer" data-mb-for="ch19-ex01">

**19.1 解。** 两等权相位因子的平均为
$$
 \Gamma=e^{\mathrm i\phi_0}\cos(\pi/3)=\tfrac12 e^{\mathrm i\phi_0}.
$$
输入 $s_1=0$、$s_2+\mathrm i s_3=1$，所以输出为
$$
 \bar s=(0,\tfrac12\cos\phi_0,\tfrac12\sin\phi_0),\qquad
 |\bar s|=1/2.
$$
每个频率处的偏振度仍为一，而两个方向不同的相干矩阵平均后偏振度减为一半。

</div>

<div data-mb-solution="ch19-ex02-answer" data-mb-for="ch19-ex02">

**19.2 解。** 高斯谱的横向幅度缩减因子为 $|\Gamma|=|\chi(\tau)|=e^{-\sigma^2\tau^2/2}$。令其等于 $1/2$ 并取自然对数，
$$
 -\sigma^2\tau^2/2=-\log2
 \quad\Longleftrightarrow\quad
 |\tau|\sigma=\sqrt{2\log2}.
$$
该条件与中心相位 $\phi_0$ 无关，因为中心相位只旋转平均横向向量而不改变其模。

</div>

<div data-mb-solution="ch19-ex03-answer" data-mb-for="ch19-ex03">

**19.3 解。** 矩形谱的因子为 $\chi(\tau)=\sin(\tau\Delta)/(\tau\Delta)$，非零正 $\tau$ 的零点恰在 $\tau\Delta=j\pi$（正整数 $j$）。所以最小正零点为
$$
 \tau=\pi/\Delta.
$$
此时 $\Gamma=0$，横向分量 $(s_2,s_3)$ 平均后为零，但固定轴分量保持 $\bar s_1=s_1$，故输出偏振度为 $|s_1|$，并不总等于零。

</div>

<div data-mb-solution="ch19-ex04-answer" data-mb-for="ch19-ex04">

**19.4 解。** 原输入的模平方为 $9/25+16/25=1$，是纯偏振。由 (19.3)，平均输出偏振度平方为
$$
 |\bar s|^2=(3/5)^2+(1/2)^2(4/5)^2
 =\frac9{25}+\frac4{25}=\frac{13}{25}.
$$
因此偏振度为 $\sqrt{13}/5<1$，是部分偏振。这里只给定了 $|\Gamma|$，足够确定偏振度，但具体横向分量的方向还需要知道 $\Gamma$ 的相位。

</div>

<div data-mb-solution="ch19-ex05-answer" data-mb-for="ch19-ex05">

**19.5 解。** 当 $\Gamma=0$，由式 (19.2)，$\bar s=(s_1,0,0)$。若输入为 $s=(1,0,0)$，输出仍为 $(1,0,0)$，偏振度一，完全保留纯偏振。若输入为 $s=(0,1,0)$，输出为 $(0,0,0)$，对应归一化相干矩阵 $I/2$、完全不偏振。因为去偏只影响垂直于固定延迟轴的横向分量，两种输入分别平行和垂直于该轴，所以不矛盾。

</div>

## 第二十章

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

**20.1 解。** 旋转在中心的导数向量为 $v_1=\alpha e\times n$。由于 $n\perp e$ 且两者都是单位向量，$|v_1|^2=\alpha^2$。均匀谱给 $m_2=1/3,m_3=0$，故定理20.2 得
$$
 1-P_h^2=\alpha^2 h^2/3+O(h^4).
$$
又 $P_h\to1$，展开 $1-P_h=(1-P_h^2)/(1+P_h)$，便有
$$
 1-P_h=\alpha^2h^2/6+O(h^4).
$$
后式余项之所以仍为四次，是因为 $1-P_h=O(h^2)$，分母 $1+P_h=2+O(h^2)$。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

**20.2 解。** 任何绕固定轴 $e$ 的空间旋转都把 $e$ 映成其自身，所以无论频率、谱宽或相位延迟为何，只要旋转轴仍固定，$Y_h(\xi)=R(\omega_0+h\xi)e=e$ 恒成立。平均向量为 $\bar s_h=e$，偏振度 $P_h=1$。方差恒等式 (20.1) 两边均为零。这一结论是精确的，不需要将 $h$ 取小或使用局部二阶近似。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

**20.3 解。** 固定轴转角为 $\beta(\omega-\omega_0)^2$，中心处角度和一阶角导数均为零，因此 $v_1=0$，二阶方向导数为 $v_2=2\beta e\times n$。输入 $n\perp e$，故 $|v_2|^2=4\beta^2$。代入 $m_2=1/3,m_4=1/5$ 得
$$
 1-P_h^2=\frac{h^4}4(1/5-1/9)4\beta^2+O(h^5)
 =\frac4{45}\beta^2h^4+O(h^5).
$$
偏振度本身的损失为
$$
 1-P_h=\frac2{45}\beta^2h^4+O(h^5).
$$
若 $\beta=0$ 则变换处处为恒等，这两个四次系数自然消失。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

**20.4 解。** 在两点谱 $\xi=\pm1$ 上，$\xi^2=1$ 恒成立，所以 $m_2=m_4=1$，$m_4-m_2^2=0$。如果 $v_1=0$，(20.3) 的四次项因而消失。对固定轴二次角度 $\beta(\omega-\omega_0)^2$，两个实际频率 $\omega_0\pm h$ 的旋转角均等于 $\beta h^2$，输出方向完全相同。故平均向量仍是一个单位旋转向量，$P_h=1$ 对所有在模型范围内的 $h$ 成立；这比仅知道四次系数为零更强。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

**20.5 解。** 由 (20.5)，$R_1(\omega_0)=I$，所以总导数轴为 $a=e_1+e_2$、模平方为二。若输入 $n=(e_1+e_2)/\sqrt2$，则 $a\times n=0$，一阶输出方向导数消失；当谱满足定理的光滑性及矩假设时，平方偏振度损失没有二次项，至多四次量级。对 $n=e_3$，有 $a\cdot n=0$，故 $|v_1|^2=|a|^2=2$，(20.2) 的二次项为 $2m_2h^2$。只要谱有正方差，这项就非零。因此同一组组合旋转的窄带去偏强弱明显依赖输入方向，不能仅由两段旋转导数的大小决定。

</div>

## 第二十一章

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

**21.1 解。** 矩阵 $T_1=\left(\begin{smallmatrix}1&c_1\\\bar c_1&1\end{smallmatrix}\right)$ 的特征方程为 $(1-\lambda)^2-|c_1|^2=0$，故本征值为 $1+r,1-r$，均非负。选节点 $z_1=e^{\mathrm i\theta},z_2=-e^{\mathrm i\theta}$，权重 $w_1=(1+r)/2,w_2=(1-r)/2$，则权重非负且总和为一，且
$$
 w_1z_1+w_2z_2=(w_1-w_2)e^{\mathrm i\theta}=re^{\mathrm i\theta}=c_1 .
$$
当 $r=1$ 时后一权重为零，剩单点；当 $r=0$ 时可任取 $\theta$，一阶矩始终为零而相位分布未必相同。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

**21.2 解。** 因 $c_1^2=-1/4,\ |c_1|^2=1/4$，由 (21.4) 得 $c_2$ 必满足
$$
 |c_2+1/4|\le3/4 .
$$
圆盘中心为 $-1/4$，半径 $3/4$。若 $c_2=1$，则左边等于 $5/4$，大于 $3/4$，故不相容。尽管 $|c_1|=1/2$、$|c_2|=1$ 都不超过一，但各阶读数分别可实现，并不说明它们能由同一概率相位分布同时实现。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

**21.3 解。** 这里 $c_2-c_1^2=-1/2-1/4=-3/4$，模为 $3/4=1-|c_1|^2$，所以恰取等。方向角可取 $\theta=\pi/2$，命题21.3 说明两个节点位于过实点 $1/2$ 的竖直直线与单位圆的交点，即
$$
 z_\pm=\frac12\pm\frac{\sqrt3}2\mathrm i .
$$
因为均值的虚部为零，两节点权重必须各为 $1/2$。核对一阶矩 $(z_++z_-)/2=1/2$；二阶矩为两节点平方实部的平均，即 $1/4-3/4=-1/2$。因此该分布符合两阶读数。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

**21.4 解。** 若 $c_1=c_2=0$ 且 $c_0=1$，则 $T_2=I_3$，严格正定。令 $\zeta=e^{2\pi\mathrm i/3}$，等权取节点 $1,\zeta,\zeta^2$，或等权取节点 $e^{\pi\mathrm i/3},e^{\pi\mathrm i/3}\zeta,e^{\pi\mathrm i/3}\zeta^2$。第一份测度的一阶和二阶矩分别为
$$
 \frac{1+\zeta+\zeta^2}3=0,\qquad
 \frac{1+\zeta^2+\zeta^4}3=0.
$$
第二份的两阶矩仅分别多乘旋转因子 $e^{\pi\mathrm i/3}$、$e^{2\pi\mathrm i/3}$，仍为零。但节点集合不同，所以两份概率相位分布不同。正定性认证相容，并不认证唯一。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

**21.5 解。** 由联合圆盘约束和三角不等式，
$$
 |c_2|\le|c_2-c_1^2|+|c_1|^2
       \le1-|c_1|^2+|c_1|^2=1 .
$$
但逆推不成立。例如 $c_1=1/2,c_2=-1$，两者的模均不超过一，而 $|c_2-c_1^2|=5/4>3/4$，违反 (21.4)。因此相对每一阶单独检查模值只是联合矩相容性的必要条件。

</div>

## 第二十二章

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

**22.1 解。** 矩阵为
$$
 T_2=\begin{pmatrix}1&0&-1\\0&1&0\\-1&0&1\end{pmatrix}.
$$
它的本征值为 $0,1,2$，所以正半定、秩为二。此时 $T_{r-1}=I_2$，(22.3) 给 $(q_0,q_1)^T=(1,0)^T$，故 $Q(z)=z^2+1$ 的零点为 $\mathrm i,-\mathrm i$。权重之和为一，且一阶矩为 $\mathrm i(w_1-w_2)=0$，故各为 $1/2$。二阶矩核对为 $-1$。由定理22.2，这个概率相位分布唯一。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

**22.2 解。** 直接从节点的不同幂求和，得到
$$
 c_1=\frac14+\frac{\mathrm i}{4},\qquad
 c_2=\frac12,\qquad
 c_3=\frac14-\frac{\mathrm i}{4}.
$$
三个节点的首一消去多项式为
$$
 Q(z)=(z-1)(z-\mathrm i)(z+1)
      =(z^2-1)(z-\mathrm i)
      =z^3-\mathrm i z^2-z+\mathrm i .
$$
三节点正权且互异，所以取 $N=3$ 时 $T_3$ 的秩为三，小于矩阵维数四。给定零阶到三阶矩即可以按照定理22.2 唯一反演出这个相位分布；其任何另一份实现也必须集中在 $Q$ 的零点上，并具有同样的三项权重。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

**22.3 解。** 假定 $N\ge1$。由定理21.1，秩一时至少存在一个至多单节点的实现，而总质量为一迫使它恰为 $\delta_z$，$|z|=1$。所以 $c_1=z$、$c_k=z^k=c_1^k$，且由定理22.2 实现唯一。$|c_1|=1$ 是必须得到的性质，不需要再作为独立假设；也可以从 $T_1$ 作为 $T_N$ 的主子矩阵具有秩一看出，$\det T_1=1-|c_1|^2=0$。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

**22.4 解。** 由 $N^2\varepsilon^2/2=16\cdot10^{-4}/2$，得
$$
 \max_{0\le k\le4}|\cos(k\varepsilon)-1|\le0.0008 .
$$
两节点分布有两个互异单位圆节点和正权，故 $\operatorname{rank}T_4=2$；单点分布有 $\operatorname{rank}T_4=1$。如果观测每阶矩允许至少 $0.0008$ 的绝对误差，则单点分布和该两节点准确矩数据的每阶差都在误差范围内，因此在没有其他约束时不能排除单点模型。这说明精确秩判断和带噪数据的节点数辨识属于不同问题。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

**22.5 解。** 因 $e^{2\mathrm i\omega}$ 的周期为 $\pi$，两份非负频率上的概率谱测度可取
$$
 \mu_A=\tfrac12\delta_0+\tfrac12\delta_{\pi/2},
 \qquad
 \mu_B=\tfrac12\delta_{\pi}+\tfrac12\delta_{3\pi/2}.
$$
它们映射到单位圆上都得到 $\tfrac12\delta_1+\tfrac12\delta_{-1}$，所以所有整数阶相位矩共同满足 $c_{2j}=1,c_{2j+1}=0$。频率谱本身却不同。若预先约束频率位于半开区间 $[0,\pi)$，则相位映射在这一区间内一一对应，此时 $1$ 的唯一原像为零，$-1$ 的唯一原像为 $\pi/2$，只能恢复 $\mu_A$。

</div>

## 第二十三章

[返回第二十三章习题](23_positive_phase_moments_minimum_polynomial_and_zero_geometry.md#习题)

<div data-mb-solution="ch23-ex01-answer" data-mb-for="ch23-ex01">

**23.1 解。** $q$ 是正幂 $z,\dots,z^N$ 的线性组合，所以 $\int\bar q p\,d\nu=0$。展开平方，
$$
 \int|p+q|^2d\nu=\int|p|^2d\nu+\int|q|^2d\nu .
$$
若 $q\ne0$，按严格正定性最后一项严格正；若 $q=0$，两边相等。这不用先求导，直接看出了最小者及其唯一性。

</div>

<div data-mb-solution="ch23-ex02-answer" data-mb-for="ch23-ex02">

**23.2 解。** 正交方程 $c_{-1}+a_1=0$ 给 $a_1=i/2$。因此
$$
    p(z)=1+(i/2)z,\qquad P(z)=z-i/2,\qquad \delta_1=3/4 .
$$
$p$ 的根为 $2i$，$P$ 的根为 $i/2$；互为共轭倒数，并分别严格在单位圆外、内。这也核对了系数需要取共轭而不只是倒序。

</div>

<div data-mb-solution="ch23-ex03-answer" data-mb-for="ch23-ex03">

**23.3 解。** 此时 $T_N=I$，固定 $a_0=1$ 后其余系数取零最省平方范数。所以 $p=1$、$\delta_N=1$，$P=z^N$。$P$ 的所有根皆为零，来自规定的反转次数比 $p$ 的实际次数高，并不对应 $p$ 的有限零点。只对非零根才使用共轭倒数关系。

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

**23.4 解。** 单位圆上 $P=z^N\bar p$，所以
$$
  \int \bar z^j P(z)d\nu(z)
     =\int z^{N-j}\overline{p(z)}\,d\nu(z)
     =\overline{\int \bar z^{N-j}p(z)d\nu(z)} .
$$
当 $j<N$，$N-j$ 恰为 $1,\ldots,N$ 之一，故右端为零。$j=N$ 的值为 $\delta_N$，不是这组低次正交的一部分。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

**23.5 解。** 对 $0<r<1$，$p=1-rz$ 的根为 $1/r$，$P=z-r$ 的根为 $r$，两者都趋一；$\delta_1=1-r^2$ 趋零。到 $r=1$ 时最小平方为零，矩阵失去严格正定，且圆上恰有根。相容分布由一阶矩模等于一而集中在 $z=1$；不能继续把它视为普通的处处正连续谱。

</div>

## 第二十四章

[返回第二十四章习题](24_phase_moment_log_spectrum_extension_and_recurrence.md#习题)

<div data-mb-solution="ch24-ex01-answer" data-mb-for="ch24-ex01">

**24.1 解。** 一阶时 $\bar a_1=-c_1$，递推 $c_j=c_1c_{j-1}$（$j>1$），从 $c_0=1$ 得 $c_j=c_1^j$。但第二十一章的一阶、二阶相容圆盘表明，当 $|c_1|<1$，还有半径 $1-|c_1|^2>0$ 的圆盘允许各个其他 $c_2$。选择 $c_2=c_1^2$ 是本章连续谱准则的结果，不是旧读数已经给出它。

</div>

<div data-mb-solution="ch24-ex02-answer" data-mb-for="ch24-ex02">

**24.2 解。** 将 $c_1=0,c_2=r$ 代入线性方程，得 $a_1=0,a_2=-r,\delta_2=1-r^2$，故 $p=1-rz^2$。式 (24.3) 给 $c_j=r c_{j-2}$，从 $c_0=1,c_1=0,c_2=r$ 归纳，全部奇数阶为零，$c_{2k}=r^k$。这与密度以 $\pi$ 为角周期吻合。

</div>

<div data-mb-solution="ch24-ex03-answer" data-mb-for="ch24-ex03">

**24.3 解。** 记 $a_*=\min_{|z|=1}|p(z)|^2>0$。奇异部分至少消耗 $a_*s$ 的 $\int|p|^2$ 预算，所以 $\int f/f_*\,dm\le1-a_*s/\delta_N$。由 Jensen，原谱相对最优谱的平均对数损失至少为
$$
       -\log(1-a_*s/\delta_N)\ge a_*s/\delta_N.
$$
若括号为零，绝对连续密度几乎处处为零，其平均对数是负无穷，损失读作正无穷。这一界只用于仍满足原矩的混合测度。

</div>

<div data-mb-solution="ch24-ex04-answer" data-mb-for="ch24-ex04">

**24.4 解。** $N=1,c_1=i/2$ 给 $\delta_1=1-|i/2|^2=3/4$，故最优平均对数为 $\log(3/4)<0$。均匀密度恒为一，其平均对数为零，但它的一阶矩为零，不满足指定的 $i/2$。不能用一个不相容谱的更大数值否定在可行集合中的极大性。

</div>

<div data-mb-solution="ch24-ex05-answer" data-mb-for="ch24-ex05">

**24.5 解。** 两谱都相容，故 $\int |p|^2 f\,dm=\delta_N=\int |p|^2 f_*\,dm$。由于 $|p|^2 f_*=\delta_N$，代入后消掉常数得 $\varepsilon\int h\,dm=0$。对有界 $h$ 取足够小的 $\varepsilon$，展开 $\log(1+\varepsilon h)=\varepsilon h-\varepsilon^2 h^2/2+O(|\varepsilon|^3|h|^3)$。积分后一次项为零，故平均对数变化为
$$
     -\frac{\varepsilon^2}2\int h^2\,dm
          +O\!\left(|\varepsilon|^3\int |h|^3\,dm\right).
$$
它从二阶开始下降，除非扰动几乎处处为零。

</div>

## 第25章　测得前几阶相位矩后，下一个复数读数能落在哪里

<div data-mb-solution="ch25-ex01-answer" data-mb-for="ch25-ex01">

$c_1=0$ 时 $p_1=1,P_1=z,\delta_1=1$，所以 $d_1=0$，$c_2$ 可行盘为 $|c_2|\le1$。严格可行时 $\rho_1=c_2$，故 $P_2=z^2-c_2$、$p_2=1-\bar c_2z^2$、$\delta_2=1-|c_2|^2$。

</div>

<div data-mb-solution="ch25-ex02-answer" data-mb-for="ch25-ex02">

$p_1=1-\bar c z,P_1=z-c,\delta_1=1-|c|^2$。因为 $\langle1,zP_1\rangle=c_2-c^2$，故圆心为 $c^2$、半径 $1-|c|^2$、反射参数 $\rho_1=(c_2-c^2)/(1-|c|^2)$。递推给 $P_2=z^2-cz-\rho_1(1-\bar c z)$。

</div>

<div data-mb-solution="ch25-ex03-answer" data-mb-for="ch25-ex03">

中心 $c_1^2=1/4$，半径 $3/4$，输入 $-1/2$ 的差为 $-3/4$，故 $\rho_1=-1$。首一零范数多项式
$P_2=z(z-1/2)+(1-z/2)=z^2-z+1$，根为 $e^{\pm i\pi/3}$。两节点关于实轴共轭，要求 $c_1=1/2$ 为实数，虚部方程使权重相等，故各为 $1/2$。再核对其二阶矩为 $\cos(2\pi/3)=-1/2$，满足新读数。

</div>

<div data-mb-solution="ch25-ex04-answer" data-mb-for="ch25-ex04">

由上述零矩，$p_n=1,P_n=z^n,\delta_n=1$，中心 $d_n=0$，可行盘 $|c_{n+1}|\le1$。边界 $\rho_n=e^{i\theta}$ 给 $P_{n+1}=z^{n+1}-e^{i\theta}$，各节点 $z_j=\exp(i(\theta+2\pi j)/(n+1))$，$0\le j\le n$。等权 $1/(n+1)$ 的前 $n$ 个非零阶矩由根单位和为零，$n+1$ 阶为 $e^{i\theta}$。边界实现唯一（定理25.2），因此这些权重就是唯一权重。

</div>

<div data-mb-solution="ch25-ex05-answer" data-mb-for="ch25-ex05">

$d_1=(i/2)^2=-1/4$，$\delta_1=1-1/4=3/4$，可行盘为 $|c_2+1/4|\le3/4$。若 $c_2=-1/4$，$\rho_1=0$，所以 $\delta_2=\delta_1=3/4$，且 $p_2=p_1$。新增可变系数对应的方向与旧极小多项式没有产生进一步投影分量，故极小值不降低。

</div>

## 第26章　正定圆周矩的多步延拓如何累积平均对数的损失

<div data-mb-solution="ch26-ex01-answer" data-mb-for="ch26-ex01">

$\delta_1=1-1/4=3/4$，$\delta_2=(3/4)(1-1/9)=2/3$，$D_2=\delta_0\delta_1\delta_2=1/2$。平均对数最优值 $S_2=\log(2/3)$。

</div>

<div data-mb-solution="ch26-ex02-answer" data-mb-for="ch26-ex02">

$\delta_N=\prod_{j=0}^{N-1}(1-(j+2)^{-2})=\prod_{k=2}^{N+1}((k-1)/k)((k+1)/k)$。两乘积各自望远镜化，得
$$
 \delta_N=\frac1{N+1}\frac{N+2}{2}=\frac{N+2}{2(N+1)} .
$$
所以极限 $1/2>0$，与反射参数模的平方和 $\sum_{k\ge2}k^{-2}$ 收敛相符。

</div>

<div data-mb-solution="ch26-ex03-answer" data-mb-for="ch26-ex03">

$\delta_N=\prod_{k=2}^{N+1}(1-1/k)=1/(N+1)\to0$。每个因子均严格正，且每一个新反射参数模严格小于一，所以所有有限 Toeplitz 矩阵由定理26.2 保持正定。但是随着阶数趋于无穷，紧致有限阶段的平方范数极小值仍可趋零。这里 $\sum|\rho_j|^2=\sum_{k\ge2}1/k=\infty$，与 (26.3) 相合。

</div>

<div data-mb-solution="ch26-ex04-answer" data-mb-for="ch26-ex04">

由第二十四章一阶最大平均对数密度及定理26.4，补全密度为
$f_1(z)=(1-|c|^2)/|1-\bar c z|^2$。由第24章递推，各正阶矩恰为 $c_k=c^k$（$k\ge1$）。也可由圆上两个几何级数展开再积分得到。对于所有 $n\ge1$，$\delta_n=\delta_1=1-|c|^2$，因为其余反射参数全为零。补全是均匀圆周测度恰当 $c=0$；否则第一阶矩本身非零，与均匀测度不同。

</div>

<div data-mb-solution="ch26-ex05-answer" data-mb-for="ch26-ex05">

令 $u=|\rho_n|^2\in[0,1)$。由 $-\log(1-u)=\int_0^u(1-v)^{-1}dv\ge u$；若 $u\le1/2$，积分被积函数至多二，因此下降量至多 $2u$。当 $|\rho_n|=1$，$T_{n+1}$ 半正定、$\delta_{n+1}=0$，唯一相容测度为有限原子，不存在正的连续密度的同类候选；把平均对数定义为绝对连续密度的对数积分，只能得到负无穷，因为其绝对连续部分为零。于是此时不可报告一个有限的最优 $S_{n+1}$，也不能套用分母在圆上无零点的正定情形公式。

</div>


## 第二十七章习题解答

<div data-mb-solution="ch27-ex01-answer" data-mb-for="ch27-ex01">

此时 $T_n=I$、$P_n=z^n,p_n=1,\delta_n=1$。单项式基正交归一，$U_\rho z^j=z^{j+1}$ 对 $0\le j<n$，而 $U_\rho z^n=\rho$，故其特征方程是 $z^{n+1}=\rho$。所有节点均在同一正多边形上。$K_n(\zeta,\zeta)=\sum_{j=0}^n|\zeta|^{2j}=n+1$，故每个权重为 $1/(n+1)$。$n=0$ 时唯一节点就是 $\rho$。

</div>

<div data-mb-solution="ch27-ex02-answer" data-mb-for="ch27-ex02">

$T_1=\begin{pmatrix}1&r\\r&1\end{pmatrix}$，$V(1)=(1,1)$，故 $\mathcal K_1(1)=2/(1+r)$，最大质量 $(1+r)/2$。$P_1=z-r,p_1=1-rz$，在 $\zeta=1$ 的参数为 $1$，于是 $Q_1=z(z-r)-(1-rz)=z^2-1$，节点为 $1,-1$。由权重和及第一矩，测度为 $(1+r)\delta_1/2+(1-r)\delta_{-1}/2$。

</div>

<div data-mb-solution="ch27-ex03-answer" data-mb-for="ch27-ex03">

若 $P_n=z^n+\sum_{j=0}^{n-1}b_{nj}z^j$，则
$$
 U_\rho^{n+1}1+\sum_{j=0}^{n-1}b_{nj}U_\rho^{j+1}1
       =U_\rho P_n=\rho p_n.
$$
与 $1$ 取内积，并用 $\langle1,p_n\rangle=\delta_n$，得新矩
$$
 c_{n+1}'=-\sum_{j=0}^{n-1}b_{nj}c_{j+1}+\rho\delta_n
           =d_n+\rho\delta_n .
$$
它恰位于中心 $d_n$、半径 $\delta_n$ 的圆盘边界，参数与 (25.1) 完全一致。

</div>

<div data-mb-solution="ch27-ex04-answer" data-mb-for="ch27-ex04">

不同节点对应酉算子的不同本征值，所以各自的核向量 $k_\zeta,k_\eta$ 正交。由再生性，$k_\zeta(\eta)=\langle k_\eta,k_\zeta\rangle=0$。因此 $\ell_\zeta=k_\zeta/\mathcal K_n(\zeta)$ 在节点 $\zeta$ 上等于一，在其余所有节点上为零。共有 $n+1$ 个，且其节点取值向量线性无关，故构成 $\mathcal H_n$ 的插值基。

</div>

<div data-mb-solution="ch27-ex05-answer" data-mb-for="ch27-ex05">

这里 $P_1=z-i/2$，$p_1=1+(i/2)z$，$\delta_1=3/4$。在 $z=i$，$B(i)=i(i/2)/(1/2)=-1$，故 $\rho=-1$，$Q_{-1}=z(z-i/2)+(1+(i/2)z)=z^2+1$。两个节点 $i,-i$ 的概率须满足 $w_i+w_{-i}=1$、$w_i-w_{-i}=1/2$，所以权重分别 $3/4,1/4$。直接核算 $T_1^{-1}=\frac43\begin{pmatrix}1&-i/2\\i/2&1\end{pmatrix}$，$V(i)=(1,i)$，给 $\mathcal K_1(i)=4/3$，最大原子正是 $3/4$。

</div>

## 第二十八章习题解答

<div data-mb-solution="ch28-ex01-answer" data-mb-for="ch28-ex01">

$P_n=z^n,p_n=1,\delta_n=1$，所以 $B(z)=z^{n+1}$、$\beta(\theta)=(n+1)\theta$。节点角 $\theta_j=(\phi+2\pi j)/(n+1)$ 相隔 $2\pi/(n+1)$，而核对角为 $n+1$，故权重统一 $1/(n+1)$。参数均匀扫过时每一节点覆盖一段长度 $2\pi/(n+1)$，用 (28.6) 得圆周均匀概率，因为 $f_*=1$。

</div>

<div data-mb-solution="ch28-ex02-answer" data-mb-for="ch28-ex02">

唯一的 $a_1=r$，于是
$$
 \beta'(0)=1+\frac{1-r^2}{(1-r)^2}=\frac2{1-r},\qquad
 \beta'(\pi)=1+\frac{1-r^2}{(1+r)^2}=\frac2{1+r}.
$$
由 (28.3)，节点在 $0$ 的角速度为 $(1-r)/2$，在 $\pi$ 为 $(1+r)/2$。前者更小，尤其 $r\uparrow1$ 时前者趋零而后者趋一。

</div>

<div data-mb-solution="ch28-ex03-answer" data-mb-for="ch28-ex03">

$\rho=1$ 的两个节点是 $1,-1$，$\delta_1=1-r^2$、$p_1=1-rz$。核对角由 (28.5) 给
$$
 \mathcal K_1(1)=\frac{(1-r)^2}{1-r^2}\frac2{1-r}
                =\frac2{1+r},\qquad
 \mathcal K_1(-1)=\frac{(1+r)^2}{1-r^2}\frac2{1+r}
                =\frac2{1-r}.
$$
取倒数得权重 $(1+r)/2,(1-r)/2$，与练习27.2 相同；节点 $1$ 的权重确实达到指定相位最大上界。

</div>

<div data-mb-solution="ch28-ex04-answer" data-mb-for="ch28-ex04">

练习27.3 已证明每个补全的下一阶读数 $c_{n+1}'=d_n+e^{i\phi}\delta_n$。对 $\phi$ 均匀积分后，指数项积分为零，故平均为 $d_n$。由 (28.6)，这也正是连续谱 $f_*$ 的下一阶读数，说明它从可行圆盘中选出中心，与第二十六章的圆心延拓一致。

</div>

<div data-mb-solution="ch28-ex05-answer" data-mb-for="ch28-ex05">

任取两参数 $\rho,\rho'$，对应的概率求积对 $q$ 的积分相同。于是
$$
 |\mu_\rho(g)-\mu_{\rho'}(g)|
 =|\mu_\rho(g-q)-\mu_{\rho'}(g-q)|
 \le2\|g-q\|_\infty.
$$
对参数取上确界即得结论，且可对所有满足次数约束的 $q$ 取下确界。这个界只用共有的矩与概率归一性，完全不需要逐一匹配两个离散节点的位置；严格交错的不同节点也符合它。

</div>


## 第二十九章

<div data-mb-solution="ch29-ex01-answer" data-mb-for="ch29-ex01">

此时 $w=1$，变分测试值为 $\int(g-1-\log g)\,dm$。标量函数在 $g>0$ 时非负、且仅在 $g=1$ 处为零。因此 $g\equiv1$ 达到下确界零。若另一连续正 $g$ 也使积分为零，连续性与均匀测度在每个非空开弧具有正质量说明非负被积函数处处零，从而 $g\equiv1$。唯一性成立。

</div>

<div data-mb-solution="ch29-ex02-answer" data-mb-for="ch29-ex02">

$w=1-s$，故 $\mathcal S(\nu)=\log(1-s)$。取常数 $a=1/(1-s)$。对每个整数 $M$ 足够大，在 $1$ 的一个长度趋零的开弧 $J_M$ 上选连续函数 $g_M$，取值在 $[1/M,a]$，点 $1$ 处为 $1/M$，开弧外恒为 $a$。例如按到 $1$ 的弧长距离线性过渡。选 $m(J_M)\le1/M$，则 $\int g_M\,dm\to a$，且 $\int\log g_M\,dm\to\log a$，因为弧内对数差的绝对积分至多为 $M^{-1}(\log M+|\log a|)\to0$。于是测试值趋
$$
 (1-s)a-1-\log a=\log(1-s).
$$
对任意严格正连续的 $g$，有 $(1-s)g-1-\log g\ge\log(1-s)$，并且奇异贡献 $s g(1)>0$，因而测试值严格大于目标值，不能取得下确界。

</div>

<div data-mb-solution="ch29-ex03-answer" data-mb-for="ch29-ex03">

所有 $|\rho_j|=r<1$，由定理26.2存在唯一相容测度且各截断正定。由 (26.1)，$\delta_n=(1-r^2)^n\to0$，故 $\mathcal S(\nu)=-\infty$。这只说明绝对连续密度的负对数积分无穷（包括它可能在正测度集合上消失），不单独证明绝对连续部分为零。例如另一个有密度的测度取密度在半圆为二、另一半圆为零，其平均对数同样为负无穷。因此这个平均对数信息不足以辨别是否纯奇异。

</div>

<div data-mb-solution="ch29-ex04-answer" data-mb-for="ch29-ex04">

由 (26.1)，
$$
 \delta_n=\prod_{k=2}^{n+1}(1-k^{-2})
 =\frac{n+2}{2(n+1)}.
$$
可通过拆为 $(k-1)(k+1)/k^2$ 望远镜消去得到。故 $\delta_\infty=1/2$，由 (29.6) 得 $\mathcal S(\nu)=\log(1/2)=-\log2$。再由 (29.9) 得 $(\det T_N)^{1/(N+1)}\to1/2$。

</div>

<div data-mb-solution="ch29-ex05-answer" data-mb-for="ch29-ex05">

任意连续函数 $h$ 在紧圆周上一致连续，其在 $j$ 个等距点上的均匀平均恰是把角度积分作等间距 Riemann 和，因而趋于 $\int h\,dm$，即弱收敛。每个 $\nu_j$ 都纯原子，绝对连续密度为零，故 $\mathcal S(\nu_j)=-\infty$；极限 $m$ 的平均对数为零。于是 $\limsup_j\mathcal S(\nu_j)=-\infty<0=\mathcal S(m)$，符合上半连续性但否定一般连续性。

</div>

## 第三十章

<div data-mb-solution="ch30-ex01-answer" data-mb-for="ch30-ex01">

若 $u\le1-a$，(30.6) 右侧为 $(1-u)^2/2\ge a^2/2$。若 $u\ge1+a$，写 $v=u-1\ge a$，则
$$
 \frac{v^2}{2(1+v)}\ge\frac{a^2}{2(1+a)},
$$
因为交叉相乘后差值为 $(v-a)(v+a+av)\ge0$。两支合并得所求下界，不需对 $\ell$ 直接求导。

</div>

<div data-mb-solution="ch30-ex02-answer" data-mb-for="ch30-ex02">

由 (30.8)，$\int|w/f_n-1|dm\le2\sqrt{10^{-4}}=0.02$。对非负误差使用 Markov 不等式，
$$
 m(|w/f_n-1|>1/5)\le5(0.02)=0.1 .
$$
两者是从有限矩和平均对数差推得的相对比值误差界，不是 $\int|w-f_n|$ 的同一数值界。

</div>

<div data-mb-solution="ch30-ex03-answer" data-mb-for="ch30-ex03">

取 $s=1/2$，对 $n\ge1$，
$$
 \delta_n=\frac{n+2}{2(n+1)},\qquad p_n(1)=\frac1{n+1},
 \qquad f_n(1)=\frac{(n+2)(n+1)}2 .
$$
这些式子由 (30.11)–(30.13) 直接代入。真实绝对连续密度为 $1/2$，奇异质量为 $1/2$。故由 (30.9)–(30.10)，$\int|f_n-1/2|dm\to1/2$，并且 $d_{\mathrm{TV}}(f_n\,dm,\nu)\to1/2$。采用本章概率总变差距离的约定，二者恰巧有相同极限，但其定义不同。

</div>

<div data-mb-solution="ch30-ex04-answer" data-mb-for="ch30-ex04">

因 $\nu_s=s\delta_1$，由 (30.11)、(30.13)，
$$
 \frac{\int|p_n|^2d\nu_s}{\delta_n}
 =\frac{s(1-s)}{(1+ns)(1+(n-1)s)} .
$$
而
$$
 L_n=\log\left(\frac{1+ns}{1+(n-1)s}\right)
 =\log\left(1+\frac{s}{1+(n-1)s}\right)
 \sim\frac1n .
$$
前一项渐近为 $(1-s)/(s n^2)$，所以比值趋零。奇异概率质量 $s$ 明明保持非零，其由极小多项式重新加权后的损失却快速消失。

</div>

<div data-mb-solution="ch30-ex05-answer" data-mb-for="ch30-ex05">

若某个 $T_n$ 非正定，它仍为半正定 Gram 矩阵，但会有非零多项式 $p$（次数不超过 $n$）满足 $\int|p|^2d\nu=0$，从而支持被限制在有限零点，与无限支持矛盾。因此所有截断正定，构造 $f_n\,dm$ 合法；由第29章的三角多项式逼近论证，$f_n\,dm$ 弱收敛到 $\nu$。然而 $\nu$ 纯奇异，存在 $m$ 零测集承载全部原测度质量；任一 $f_n\,dm$ 在该集合的质量为零，故总变差距离至少一，也至多一，恒为一。此时 $\mathcal S(\nu)=-\infty$，不满足定理30.2的有限平均对数条件，所以不违反该定理。

</div>


## 第三十一章

<div data-mb-solution="ch31-ex01-answer" data-mb-for="ch31-ex01">

由 (25.1)，$\rho_0=c_1=a$（$\delta_0=1$），$q_0=\sqrt{1-|a|^2}$。递推给
$$
 \phi_1=(z-a)/q_0,\qquad
 \phi_1^*=(1-\overline a z)/q_0.
$$
于是 $a\cdot1+q_0\phi_1=z$，$q_0\cdot1-\bar a\phi_1=(q_0^2+|a|^2-\overline a z)/q_0=\phi_1^*$，恰为 (31.3) 的两行。

</div>

<div data-mb-solution="ch31-ex02-answer" data-mb-for="ch31-ex02">

$\Theta^*=\begin{pmatrix}\bar\rho&q\\q&-\rho\end{pmatrix}$，相乘可见对角为 $|\rho|^2+q^2=1$，非对角分别为 $\bar\rho q-q\bar\rho=0$ 及其共轭，所以 $\Theta^*\Theta=I$。行列式 $-|\rho|^2-q^2=-1$。显然两非对角元相等，故复对称；若 $\rho$ 不实，则对角元并非全实，因此矩阵不 Hermitian。

</div>

<div data-mb-solution="ch31-ex03-answer" data-mb-for="ch31-ex03">

均匀测度使各整数阶单项式正交归一，故首一普通正交多项式恰为 $P_n=z^n$、$p_n=1$、$\delta_n=1$，由递推 $\rho_n=0$，标准化结果一样。于是 (31.4) 给 $\chi_{2k}=z^{-k}$、$\chi_{2k+1}=z^{k+1}$。前五个函数为 $1,z,z^{-1},z^2,z^{-2}$。

</div>

<div data-mb-solution="ch31-ex04-answer" data-mb-for="ch31-ex04">

乘以 $z$ 给 $z\chi_0=\chi_1$、$z\chi_1=\chi_3$，所以 $\mathcal C\mathbf e_0=\mathbf e_1,\ \mathcal C\mathbf e_1=\mathbf e_3$。在该情形 $\Theta_j=\begin{pmatrix}0&1\\1&0\end{pmatrix}$ 都为相邻坐标交换块。$\mathcal M\mathbf e_0=\mathbf e_0$、$\mathcal L\mathbf e_0=\mathbf e_1$；而 $\mathcal M\mathbf e_1=\mathbf e_2$、$\mathcal L\mathbf e_2=\mathbf e_3$，故乘积复核结果。

</div>

<div data-mb-solution="ch31-ex05-answer" data-mb-for="ch31-ex05">

由正文的首列首行，$(\mathcal C)_{00}=\rho_0$，且 $\mathcal C_{01}=q_0\rho_1,\mathcal C_{10}=q_0$，第一列其他元皆零，因此 $(\mathcal C^2)_{00}=\rho_0^2+q_0^2\rho_1$。由 $P_1(z)=z-\rho_0$、$\delta_1=q_0^2$，(25.1) 给 $\rho_1=(c_2-\rho_0c_1)/q_0^2$，而 $c_1=\rho_0$，恰为同一关系。

</div>

## 第三十二章

<div data-mb-solution="ch32-ex01-answer" data-mb-for="ch32-ex01">

由 (32.4)，$q_0=1$，
$$
 C=\begin{pmatrix}0&-1\\1&0\end{pmatrix}.
$$
特征多项式 $z^2+1$，特征值 $i,-i$；可以取两个单位本征向量 $(1,-i)^{\mathsf T}/\sqrt2$、$(1,i)^{\mathsf T}/\sqrt2$，所以首坐标谱权重各 $1/2$。一次矩为 $(i-i)/2=0$，也等于 $C_{00}=0$。

</div>

<div data-mb-solution="ch32-ex02-answer" data-mb-for="ch32-ex02">

由于 $q_0=q_1=1$，代入 (32.5) 得
$$
 C=\begin{pmatrix}0&0&1\\1&0&0\\0&1&0\end{pmatrix}.
$$
这是三阶循环置换，特征多项式为 $z^3-1$。由 $C\mathbf e_0=\mathbf e_1$、$C^2\mathbf e_0=\mathbf e_2$、$C^3\mathbf e_0=\mathbf e_0$，首坐标读数分别为零、零、一。原已知的前两阶矩完全复现，第三阶读数取决于边界参数（此处为一）。

</div>

<div data-mb-solution="ch32-ex03-answer" data-mb-for="ch32-ex03">

$r=3/5$ 时 $\sqrt{1-r^2}=4/5$，比例 $r/\sqrt{1-r^2}=3/4$。故由 (32.7)，$|q-\widetilde q|\le(3/4)(1/100)=3/400$。加上 $|\rho-\widetilde\rho|\le1/100=4/400$，块差范数上界为 $7/400$。

</div>

<div data-mb-solution="ch32-ex04-answer" data-mb-for="ch32-ex04">

由 (32.8)，两矩阵算子差范数至多 $1/100+1/200=3/200$，因此 (32.9) 给谱集合 Hausdorff 距离不超过 $3/200$。由 (32.10)，第五阶首坐标矩之差至多 $5\cdot3/200=3/40$。这是集合位置和指定矩读数的分别认证，并没有据此声称各个谱权重也以相同常数稳定。

</div>

<div data-mb-solution="ch32-ex05-answer" data-mb-for="ch32-ex05">

奇偶因子中仅一个含有边界标量块，另一个完全不变。该因子差矩阵所有块均为零，除最后标量差 $\beta-\widetilde\beta$，故因子差范数为 $|\beta-\widetilde\beta|$，另一因子差范数为零。(32.8) 因而给矩阵差范数至多 $|\beta-\widetilde\beta|$。实际上定理27.2说明两套酉补全复现同一批至 $n$ 阶的已知矩，所以所有 $|k|\le n$ 的矩读数差恰为零，而非仅由 (32.10) 估计出的保守界。

</div>
