# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 题解。** 由式 (1.1)，$h=1/3$，差分方程除以 $9$ 后是
$$
2(u_h)_1-(u_h)_2=1,\qquad -(u_h)_1+2(u_h)_2=0.
$$
第二式给出 $(u_h)_1=2(u_h)_2$，代入第一式可得 $u_h=(2/3,1/3)^{\mathsf T}$。

由定义 1.1，$D_h=18I_2$，$\omega D_h^{-1}b=(1/3,0)^{\mathsf T}$。将式 (1.2) 展开为
$$
u^{(m+1)}
=\begin{pmatrix}1/3\\0\end{pmatrix}
+\frac13\begin{pmatrix}
u_1^{(m)}+u_2^{(m)}\\
u_1^{(m)}+u_2^{(m)}
\end{pmatrix}.
$$
因此 $u^{(1)}=(1/3,0)^{\mathsf T}$，$u^{(2)}=(4/9,1/9)^{\mathsf T}$。直接相减得到 $e^{(2)}=(2/9,2/9)^{\mathsf T}$。

另一方面，
$$
e^{(0)}=\frac12(1,1)^{\mathsf T}+\frac16(1,-1)^{\mathsf T}.
$$
由命题 1.3，这两个方向分别是第 $1$、第 $2$ 模态的方向。它们的相角分别为 $\pi/3$ 和 $2\pi/3$，因子分别为 $2/3$ 和 $0$。所以第二项在第一轮就消失；第一项做两轮后变成 $\frac12(2/3)^2(1,1)^{\mathsf T}=(2/9,2/9)^{\mathsf T}$，与直接计算一致。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 题解。** 根据式 (1.4)，一轮后非零模态恰好消失，当且仅当
$$
1+2\cos\theta_k=0.
$$
因为 $\theta_k\in(0,\pi)$，而余弦在这个区间严格递减，唯一可能是 $\theta_k=2\pi/3$，即 $k=2(n+1)/3$。这个数是整数，当且仅当 $3$ 整除 $n+1$。写成 $n=3\ell-1$、$\ell\ge1$ 时，所求波数是 $k=2\ell$，且确有 $1\le 2\ell\le 3\ell-1$。除此之外，没有模态会在一轮内恰好消失。

同样由余弦的单调性，$k>2(n+1)/3$ 时因子为负，非零系数变号；$k<2(n+1)/3$ 时因子为正，系数保持符号。等号对应的是系数归零，不是变号。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 题解。** 对定义 1.4 的高频角，令 $t=1-\cos\theta_k$，则 $1\le t<2$。式 (1.4) 给出
$$
g_k(\omega)=1-\omega t=(2-t)(1-\omega)+(t-1)(1-2\omega).
$$
两个系数 $2-t$ 和 $t-1$ 非负且和为 $1$。取绝对值并用三角不等式，得到 $|g_k(\omega)|\le\max\{|1-\omega|,|1-2\omega|\}$。

反过来，$n$ 为奇数时，$k=(n+1)/2$ 给出 $\theta_k=\pi/2$，故 $M(\omega)\ge |1-\omega|$。每个网格的最高频角为 $\theta_n=\pi-\pi/(n+1)$。令 $n\to\infty$，这些角趋近于 $\pi$，对应的绝对因子趋近于 $|1-2\omega|$。所以上确界也不小于 $|1-2\omega|$。这就证明了公式，并说明了第二个端点值来自极限，而不要求在某个网格上实际取到。

对任意实数 $\omega$，
$$
1=|2(1-\omega)-(1-2\omega)|
\le 2|1-\omega|+|1-2\omega|
\le 3M(\omega).
$$
取 $\omega=2/3$ 时，两项的绝对值都为 $1/3$，故最小值为 $1/3$。若达到这个值，$|1-\omega|\le1/3$ 要求 $\omega\ge2/3$，而 $|1-2\omega|\le1/3$ 要求 $\omega\le2/3$，所以最优权重唯一。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 题解。** 记 $g=g_1(2/3)$。因为 $0<\theta_1\le\pi/2$，由式 (1.4) 有 $0<g<1$。命题 1.2 和命题 1.3 给出 $e^{(m)}=g^m s^{(1)}$，所以范数比例就是 $g^m$。

当 $m\ge1$ 时，
$$
1-g^m=(1-g)\sum_{j=0}^{m-1}g^j\le m(1-g).
$$
式 (1.5) 在 $k=1$ 时给出 $1-g\le\pi^2h^2/3$，所以 $g^m\ge 1-m\pi^2h^2/3$。$m=0$ 时两侧都为 $1$。若误差范数已经降到原来的一半或更低，就必须有 $1-m\pi^2h^2/3\le1/2$，即
$$
m\ge\frac{3}{2\pi^2h^2}.
$$
因为轮数是整数，也可以把右侧向上取整。这是必要轮数的下界，不是保证达到一半误差的充分轮数。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 题解。** 令 $\ell=n+1-k$。由于 $1\le k\le q$ 而 $n+1=2(q+1)$，有 $q+2\le\ell\le n$，所以按定义 1.4，第 $\ell$ 模态属于高频。在每个保留节点 $x_{2j}$ 上，
$$
s_{2j}^{(\ell)}
=\sin\!\left(2\pi j-\frac{k\pi j}{q+1}\right)
=-\sin\!\left(\frac{k\pi j}{q+1}\right)
=-s_{2j}^{(k)},
$$
其中最后一步就是式 (1.6)。因此，纯低频误差 $s^{(k)}$ 和纯高频误差 $-s^{(\ell)}$ 在所有粗节点上的值完全相同。它们在细网格上是不同向量：由命题 1.3，两个不同波数的模态非零且彼此正交。

第 1.5 节的唯一性只比较**都在低频空间中**的向量。这里第二个向量是高频的，不满足这个条件。事实上，两向量之差 $s^{(k)}+s^{(\ell)}$ 是一个非零的细网格向量，却在所有粗节点上为零，这直接说明了取样对任意细网格误差并不是一一对应的。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 题解。** 此时 $h=1/4$，$H=1/2$，粗网格只有一个内点，$A_H$ 是标量 $2/H^2=8$。对 $e=(1,2,0)^\top$ 用式（2.1），得到
$$
r=16(2-2,\ 4-1-0,\ 0-2)^\top=(0,48,-32)^\top.
$$
按式（2.4），$Rr=(0+2\cdot48-32)/4=16$，所以 $z=16/8=2$。插值给出 $Pz=(1,2,1)^\top$，因此
$$
Ce=e-Pz=(0,0,-1)^\top.
$$
新残差为 $A_hCe=(0,16,-32)^\top$，它并不为零。但 $RA_hCe=(0+2\cdot16-32)/4=0$，再求一次粗方程只能得到零校正。这里为零的是粗网格看到的残差，而不是细网格上的残差。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 题解。** 将式（2.1）代入式（2.4）。对每个 $1\le j\le m-1$，有
$$
\begin{aligned}
(RA_hv)_j
&=\frac{1}{4h^2}\big[
(2v_{2j-1}-v_{2j-2}-v_{2j})
+2(2v_{2j}-v_{2j-1}-v_{2j+1})\\
&\hspace{7em}+(2v_{2j+1}-v_{2j}-v_{2j+2})\big]\\
&=\frac{2v_{2j}-v_{2j-2}-v_{2j+2}}{4h^2}
=(A_HJv)_j.
\end{aligned}
$$
两端也适用，因为 $v_0=v_{2m}=0$，正好是 $Jv$ 所用的粗网格端点值。由 $A_H$ 可逆，粗方程的解为 $z_\ast=Je$。又由插值的偶点公式，$JP=I$，于是 $C=I-PJ$ 且 $JCe=0$。

接着，由式（2.4）的插值系数，
$$
(P^\top w)_j=w_{2j}+\tfrac12(w_{2j-1}+w_{2j+1})=(2Rw)_j.
$$
所以 $P^\top A_hCe=2RA_hCe=2A_HJCe=0$。这说明 $Ce$ 与所有插值向量在定义 2.6 的能量内积下正交。对任意粗向量 $z$，将 $e-Pz=Ce+P(z_\ast-z)$ 代入能量范数，交叉项为零，得到
$$
\|e-Pz\|_{A_h}^2=\|Ce\|_{A_h}^2+\|P(z_\ast-z)\|_{A_h}^2.
$$
第二项为零当且仅当 $P(z_\ast-z)=0$。再用 $JP=I$，这又等价于 $z=z_\ast$。因此最小值恰在 $Je$ 处唯一取得。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 题解。** 将插值向量代入式（2.1），在偶点上有
$$
(JA_hPz)_j
=\frac{2z_j-(z_{j-1}+z_j)/2-(z_j+z_{j+1})/2}{h^2}
=\frac{2z_j-z_{j-1}-z_{j+1}}{2h^2}
=2(A_Hz)_j .
$$
因此，如果误差已经是 $Pz$，粗求解给出的不是 $z$，而是 $2z$，故 $C_JPz=Pz-2Pz=-Pz$。

对一般误差，记 $B=PA_H^{-1}JA_h$。每个 $Be$ 都在 $P$ 的像中，而上面的计算给出 $BPz=2Pz$。故对每个 $e$ 有 $B^2e=2Be$，从而
$$
C_J^2=(I-B)^2=I-2B+B^2=I.
$$
所以不带平滑的两次校正恰好抵消。在这套粗算子与插值下，直接抄取残差的偶点值，并不能替代全加权限制。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 题解。** 在命题 2.3 的一个配对平面上，用 $(x,y)$ 表示系数，并记 $\|(x,y)\|_{a,b}=(ax^2+by^2)^{1/2}$。命题 2.7 的证明表明，它与该平面上的能量范数只差一个公共倍数。由式（2.6）和式（2.8），两个次序分别给出
$$
\begin{aligned}
T_1:(x,y)&\longmapsto (apx+bqy)(1,1),\\
T_2:(x,y)&\longmapsto (ax+by)(p,q).
\end{aligned}
$$
由 $a+b=1$ 和式（2.9），向量 $(1,1)$ 与 $(p,q)$ 的加权长度分别为 $1$ 和 $1/3$。对第一个映射，柯西–施瓦茨不等式给 $|apx+bqy|\le \|(x,y)\|_{a,b}/3$；对第二个映射，同一不等式给 $|ax+by|\le \|(x,y)\|_{a,b}$。因此两个映射在每个配对平面上的能量算子范数均不超过 $1/3$。

在单独的 $\varphi_m$ 上，$C$ 不改误差，$S$ 乘 $1/3$，两个次序都取到比值 $1/3$。各部分能量正交，而且两个算子都保持各部分，故在整个细网格上两者的范数也都等于 $1/3$。

范数相同不等于算子相同。对输入 $\psi$，$T_1$ 输出的 $\varphi$ 系数为 $bq$，$T_2$ 输出的则为 $bp$。每个配对都有 $b>a$，所以 $p-q=\tfrac43(b-a)>0$，这两个系数不同。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 题解。** 由命题 2.1 与 $D=(2/h^2)I$，在命题 2.3 的一个配对平面上，$S_\omega$ 的两个乘子为 $p_\omega=1-2\omega a$ 和 $q_\omega=1-2\omega b$。由式（2.6），$T_\omega$ 将系数 $(x,y)$ 映成
$$
(ap_\omega x+bq_\omega y)(p_\omega,q_\omega).
$$
沿用命题 2.7 证明中的加权范数及柯西–施瓦茨不等式，这一平面上的算子范数不超过 $\eta_\omega=ap_\omega^2+bq_\omega^2$。若 $(p_\omega,q_\omega)\ne(0,0)$，取它作为输入系数即可得到比值 $\eta_\omega$；若两者都为零，映射就是零。因而该平面上的范数恰为
$$
\begin{aligned}
\eta_\omega
&=1-4\omega(a^2+b^2)+4\omega^2(a^3+b^3)\\
&=(1-2\omega)^2+4\omega(2-3\omega)ab .
\end{aligned}
$$
这是 $ab$ 的一次函数加上常数，而 $0<ab<1/4$。在 $ab=0$ 和 $ab=1/4$ 两个端点上，右式分别为 $(1-2\omega)^2$ 和 $(1-\omega)^2$。所以每个配对平面上的范数不超过两者的最大值。在单独的 $\varphi_m$ 上，$C$ 不改变它，两次平滑各乘 $1-\omega$，该模态的比值为 $(1-\omega)^2$。由各部分的能量正交性，最大值确实是所有网格上的统一上界。

要证明这个上界就是上确界，还须看另一个端点。取 $k=1$，令 $m\to\infty$，则 $\theta=\pi/(2m)\to0$，$ab\to0$。这些平面上的范数趋向 $(1-2\omega)^2$。结合每张网格上 $\varphi_m$ 的比值，得到题中的等式。

当 $\omega=2/3$ 时，两个平方都等于 $1/9$。要使最大值不超过 $1/9$，必须同时满足 $|1-2\omega|\le 1/3$ 和 $|1-\omega|\le 1/3$，也就是 $\omega\in[1/3,2/3]\cap[2/3,4/3]$。交集只有 $2/3$，因此最小值为 $1/9$，且最优权重唯一。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 解。** $A$ 对称，且对任意 $v=(s,t)^{\mathsf T}$，
$$
v^{\mathsf T}Av=4s^2+4st+3t^2=4(s+t/2)^2+2t^2.
$$
等号仅在 $s=t=0$ 时成立，所以 $A$ 正定。$P$ 的唯一一列非零，满足命题 3.2 的满列秩条件。这里 $r=b$，式（3.1）给出 $4c=8$，所以 $c=2$，$z=(2,0)^{\mathsf T}$。

解 $Ae=b$ 得 $e=(1,2)^{\mathsf T}$。三种情形的剩余误差分别是 $(1,2)^{\mathsf T}$、$(0,2)^{\mathsf T}$ 和 $(-1,2)^{\mathsf T}$。代入上面的二次型，范数平方依次为 $24,12,8$，按定义 3.1，能量依次为 $12,6,4$。这里 $e^+=(-1,2)^{\mathsf T}$，故 $Ae^+=(0,4)^{\mathsf T}$，从而
$$
P^{\mathsf T}Ae^+=0,\qquad P^{\mathsf T}e^+=-1.
$$
把第一坐标清零并非能量最优；最优修正反而让该坐标由正变负。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 解。** $P$ 的四列都在 $\operatorname{span}\{p,q\}$ 中。反过来，$q$ 是第三列，$p$ 是第一列减第三列；而 $p,q$ 线性独立，因为它们的第一、第三坐标分别挑出各自的系数。因此可取 $Q=[\,p\ \ q\,]$。$A$ 为正对角矩阵，满足命题 3.5 的正定条件。此时 $r=Ae=(1,0,0)^{\mathsf T}$，且
$$
Q^{\mathsf T}AQ=\begin{pmatrix}3&2\\2&6\end{pmatrix},
\qquad
Q^{\mathsf T}r=\begin{pmatrix}1\\0\end{pmatrix}.
$$
解这个二阶方程，得到基 $Q$ 下的系数 $(3/7,-1/7)^{\mathsf T}$。按式（3.3），
$$
z=\tfrac17(3,2,-1)^{\mathsf T},\qquad
e^+=\tfrac17(4,-2,1)^{\mathsf T}.
$$

由命题 3.5，原粗方程的解恰好是满足 $Pc=z$ 的所有 $c$。在基 $p,q$ 下比较系数，得到
$$
c_1+2c_2+c_4=\tfrac37,\qquad c_1-c_2+c_3-c_4=-\tfrac17.
$$
取 $c_2=s$、$c_4=t$ 为自由变量，解出全部系数为
$$
c=(3/7-2s-t,\ s,\ -4/7+3s+2t,\ t)^{\mathsf T},
\qquad s,t\in\mathbb R.
$$

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 解。** 由命题 3.5，每个 $z_i$ 都唯一满足 $z_i\in S_i$ 及 $e-z_i\in S_i^{\perp_A}$，也包括 $S_i=\{0\}$ 的情形。由于 $z_1\in S_2$，对 $S_2$ 的校正在式（3.2）中取 $w=z_1$，得到
$$
\|e-z_1\|_A^2=\|e-z_2\|_A^2+\|z_2-z_1\|_A^2.
$$
正定性保证两次校正的剩余能量相等当且仅当 $z_1=z_2$。这也等价于 $e-z_1\in S_2^{\perp_A}$：若此条件成立，$z_1$ 已满足 $S_2$ 校正的唯一刻画；反过来，若 $z_1=z_2$，该条件就是 $S_2$ 校正留下的正交性。

先用 $S_1$ 校正后，新的误差可写成
$$
e-z_1=(z_2-z_1)+(e-z_2).
$$
第一项属于 $S_2$，第二项属于 $S_2^{\perp_A}$。再次用命题 3.5 的唯一性，第二次送回的向量就是 $z_2-z_1$，两次合计送回 $z_2$。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 解。** 由满列秩和正定性，命题 3.2 保证 $B$ 对称正定。从 $Bc_\ast=d$ 得 $B(c_\ast-\widetilde c)=g$。在式（3.2）中取 $z=Pc_\ast$、$w=P\widetilde c$，额外的范数平方为
$$
\|P(c_\ast-\widetilde c)\|_A^2
=(c_\ast-\widetilde c)^{\mathsf T}B(c_\ast-\widetilde c)
=g^{\mathsf T}B^{-1}g.
$$
这就给出了所求恒等式。另一方面，在式（3.2）中取 $w=0$，可知不校正时的范数平方比精确校正后大
$$
\|Pc_\ast\|_A^2=c_\ast^{\mathsf T}Bc_\ast=d^{\mathsf T}B^{-1}d.
$$
故近似校正不增加能量，当且仅当 $g^{\mathsf T}B^{-1}g\le d^{\mathsf T}B^{-1}d$。

若 $\widetilde c=\alpha c_\ast$，则 $g=(1-\alpha)d$。由于 $d\ne0$，有 $d^{\mathsf T}B^{-1}d=c_\ast^{\mathsf T}Bc_\ast>0$。严格降低能量的条件化为 $(1-\alpha)^2<1$，即 $0<\alpha<2$。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 解。** $A$ 对称且 $A^2=I_2$，所以可逆。$P$ 的唯一一列非零，故满列秩。可是 $AP=(0,1)^{\mathsf T}$，而 $Ae=(t,s)^{\mathsf T}$，所以粗方程是 $0\cdot c=t$。若 $t\ne0$，不论 $s$ 取何值都无解；若 $t=0$，所有 $c\in\mathbb R$ 都是解，且它们给出不同的修正 $(c,0)^{\mathsf T}$。

同一一维像空间的任意另一组基都可写成 $Q=\lambda P$，其中 $\lambda\ne0$。换基后方程是 $0\cdot c=\lambda t$，仍有相同的无解情形；当 $t=0$ 时，修正 $\lambda Pc$ 仍可取遍整个像空间。

命题 3.2 用正定性从 $Pd\ne0$ 推出 $(Pd)^{\mathsf T}A(Pd)>0$。这里即使 $d\ne0$，该二次型也为零。事实上，非零向量 $P$ 已满足 $w^{\mathsf T}AP=0$ 对每个 $w\in\operatorname{im}P$ 成立，因而证明中用来确保分解唯一的步骤也失效了。

</div>

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1 题解。** $A_{\mathrm c}=2$，$Q=(1,0)$，故 $\Pi=\operatorname{diag}(1,0)$、$C=\operatorname{diag}(0,1)$。$S$ 与 $A$ 交换且对称，所以 $S^\dagger=S$。由命题 4.1，
$$
C_F=\operatorname{diag}(\eta,1),\qquad
T=\operatorname{diag}(9\eta/16,1/16).
$$
这两个方向在 $A$ 内积下正交，故 $\|T\|_A=\max\{9\eta/16,1/16\}$。另一方面，$\rho=\|S^\dagger C S\|_A=1/16$，$\sigma=\|S\|_A^2=9/16$，定理 4.2 给上界 $(1+8\eta)/16$。当 $\eta=0$，上界等于第二个特征值；当 $\eta=1$，等于第一个特征值。在 $0<\eta<1$ 时，$(1+8\eta)/16$ 同时严格大于这两个特征值，因此上界只有在两个端点才取到。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2 题解。** $A$ 的特征值是 $1,3$，确为对称正定。细残差为 $Ae=(4,5)^{\mathsf T}$，粗矩阵为 $2$，限制残差为 $4$，所以精确粗解是 $c_*=2$，修正是 $(2,0)^{\mathsf T}$，剩余误差为 $Ce=(-1,2)^{\mathsf T}$。若使用 $B_{\mathrm c}=\tfrac14 I$，则粗解为 $1$，修正为 $(1,0)^{\mathsf T}$，剩余误差为 $(0,2)^{\mathsf T}$。

误差分量的计算是 $F=1-(1/4)\cdot2=1/2$、$Qe=c_*=2$，故在粗方向剩下 $FQe=1$。由命题 4.1，
$$
\|C_F e\|_A^2=\|Ce\|_A^2+\|FQe\|_{A_{\mathrm c}}^2=6+2=8.
$$
最后把剩余向量直接代入原矩阵，得到 $(0,2)A(0,2)^{\mathsf T}=8$。精确校正的余量没有被近似粗解改动；新添的平方能量来自仍未消掉的粗方向。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3 题解。** V 循环每层只向下调用一次，在层 $\ell,\ell-1,\ldots,0$ 各访问一次。故总成本是
$$
W_\ell^{\mathrm V}=\sum_{j=0}^\ell 2^j=2^{\ell+1}-1.
$$
W 循环向下每层调用两次，故在距顶层 $d$ 的层 $\ell-d$ 有 $2^d$ 次访问，各做本地工作 $2^{\ell-d}$。这一深度共做 $2^\ell$ 个工作单位，因此
$$
W_\ell^{\mathrm W}=\sum_{d=0}^{\ell}2^d2^{\ell-d}=(\ell+1)2^\ell.
$$
$d=\ell$ 为最粗层，包含 $2^\ell$ 次一单位的求解，已经与其他层一起计入。若实际程序遇零残差跳过调用，它采用的是比题设更省的计算模型。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4 题解。** 将可比较的上界数列记为 $d_0=0$、$d_\ell=1/9+(8/9)d_{\ell-1}^{\,\nu}$；右端在 $[0,1]$ 上单调，所以实际范数不超过相应 $d_\ell$。V 循环中 $\nu=1$，第二、第三层分别给
$$
d_2^{\mathrm V}=1-(8/9)^2=\frac{17}{81},\qquad
d_3^{\mathrm V}=1-(8/9)^3=\frac{217}{729}.
$$
W 循环中 $d_1^{\mathrm W}=1/9$，$d_2^{\mathrm W}=1/9+(8/9)(1/9)^2=89/729$。设 $F(t)=1/9+(8/9)t^2$。$F$ 在 $[0,1/8]$ 上递增且 $F(1/8)=1/8$，从零开始，归纳得 $0\le d_\ell<1/8$，且因 $d_1>d_0$、$F$ 在非负半轴严格递增，$d_\ell$ 严格递增。其极限存在，由连续性满足 $d=F(d)$；这方程的两个解是 $1/8$ 和 $1$，界 $d\le1/8$ 只允许前者。这只是上界数列的极限，不能据此声称实际的循环误差范数也必趋向 $1/8$。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5 题解。** 范数上界仍成立，但非负性不再成立。$F$ 自伴仍保证 $T=S^\dagger(C+PFQ)S$ 自伴。二次型公式不需要 $F$ 非负。令 $a_v=\|CSv\|_A^2$，$d=QSv$，则
$$
|\langle Tv,v\rangle_A|
\le a_v+|\langle Fd,d\rangle_{A_{\mathrm c}}|
\le a_v+\eta\|d\|_{A_{\mathrm c}}^2
=(1-\eta)a_v+\eta\|Sv\|_A^2.
$$
因此绝对值不超过定理 4.2 原上界乘 $\|v\|_A^2$。自伴算子的范数等于绝对值最大的特征值，等于单位向量二次型绝对值的最大值，故范数结论保有。

给定例子中 $A_{\mathrm c}=1$、$C=\operatorname{diag}(0,1)$、$PFQ=\operatorname{diag}(-1/2,0)$。乘上两侧的 $I_2/2$，得到 $T=\operatorname{diag}(-1/8,1/4)$，所以它不是非负的：第一个坐标方向的二次型为负。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 题解。** 细层偶点的坐标是三项粗值 $0,1,0$，奇点取左右均值并使用零端点，因而
$$
Pz=(0,0,1/2,1,1/2,0,0)^{\mathsf T}.
$$
其中细边非零差恰有四个，绝对值都是 $1/2$。因此 $(Pz)^{\mathsf T}A(Pz)=64\cdot4(1/2)^2=64$。由命题 5.1，粗矩阵的模板系数是 $64/2=32$；粗向量只有相邻两条边的差非零，绝对值都为一，所以 $z^{\mathsf T}A_{\mathrm c}z=32\cdot2=64$。

粗层物理步长是 $H=1/4$，其未经 Galerkin 缩放的模板系数为 $H^{-2}=16$，即矩阵只有 $A_{\mathrm c}$ 的一半。对 $v=Pz$，未缩放的限制残差为 $P^{\mathsf T}Av=A_{\mathrm c}z$。若错用一半大的矩阵配这个右端，得到的粗解是 $2z$，校正后留 $v-P(2z)=-Pz$。本可消去的粗方向仅改变符号，能量不变。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2 题解。** 三内点给 $m=2$。当 $k=1$，$a=\sin^2(\pi/8)=(2-\sqrt2)/4$，$b=(2+\sqrt2)/4$，故 $ab=1/8$。定理 5.2 中的因子为
$$
K(a)=\frac{3/2}{1+(4/3)(1/8)}-1=\frac{9}{7}-1=\frac27.
$$
这里 $p=(1+\sqrt2)/3,\ q=(1-\sqrt2)/3$。加权 Cauchy–Schwarz 取等号恰在 $(U,V)$ 与
$$
\left(\frac{\sqrt a\,p}{1-p^2},\frac{\sqrt b\,q}{1-q^2}\right)
$$
成比例时（取非零比例）。原因是乘上 $\operatorname{diag}(\sqrt{1-p^2},\sqrt{1-q^2})$ 后，输入向量和表示该线性泛函的向量同向或反向。分界模态的比值为 $1/8$，小于 $2/7$，故在此网格上较大的平滑损失比值来自配对平面，不来自单独分界模态。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3 题解。** 对同一模态平面，粗校正矩阵不随 $\omega$ 改变。两个平滑因子改为 $p=1-2\omega a$、$q=1-2\omega b$，其绝对值小于一。用相同的加权 Cauchy–Schwarz 步骤，最优平面比值为
$$
\begin{aligned}
K_\omega(a)&=\frac{ap^2}{1-p^2}+\frac{bq^2}{1-q^2}\\
&=\frac1{4\omega}\left(\frac1{1-\omega a}+\frac1{1-\omega b}\right)-1\\
&=\frac{2-\omega}{4\omega(1-\omega+\omega^2ab)}-1.
\end{aligned}
$$
第二行用 $1-p^2=4\omega a(1-\omega a)$，并用 $a+b=1$；第三行通分。正分母中的 $ab\ge0$ 越大，所得比值越小。单独分界模态的平滑因子为 $1-\omega$，比值 $(1-\omega)^2/[1-(1-\omega)^2]$ 等于在公式中取 $a=b=1/2$ 时之值，也被 $K_\omega^*$ 控制。细网格中取最小正波数，使 $a\to0$ 并令向量取加权等号方向，就使比值趋向 $K_\omega^*$，故这是统一最优常数。

记 $\delta=K_\omega^*/(1+K_\omega^*)$，则 $(1-\delta)K_\omega^*=\delta$。将定理 5.3 证明中的 $1/3$ 改为 $\delta$、损失界中的 $1/2$ 改为 $K_\omega^*$，同一归纳给出 $\|E_\ell\|_{A_\ell}\le\delta$。将上界化简：
$$
\delta(\omega)=1-\frac{4\omega(1-\omega)}{2-\omega}.
$$
要最小化 $\delta$，等价于最大化第二项。去掉常数 $4$ 后求导，其符号与 $2-4\omega+\omega^2$ 相同，因为分母 $(2-\omega)^2$ 为正。该式在 $(0,1)$ 只有一个根 $2-\sqrt2$，根的左侧为正，右侧为负；因此最优权重唯一，且上界为 $\delta(2-\sqrt2)=8\sqrt2-11$。这比较的是用损失估计得到的上界，不是比较各网格上的真实最坏误差。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 题解。** 补零端点后 $S$ 的第 $i$ 项是 $(v_{i-1}+v_i+v_{i+1})/3$。第一次前平滑得到 $w=(0,0,1,1,1,0,0)^{\mathsf T}/3$，精确粗误差为 $c=Jw=(0,1,0)^{\mathsf T}/3$。

先在三内点层上求一次 V 循环给 $c$ 留下的误差：平滑得 $(1,1,1)^{\mathsf T}/9$，最粗层精确消去偶点的 $1/9$，延拓是 $(1/18,1/9,1/18)^{\mathsf T}$。相减得 $(1/18,0,1/18)^{\mathsf T}$，再平滑得到
$$
E_1c=(1,2,1)^{\mathsf T}/54.
$$
回到最细层，实际送回的粗修正是 $c-E_1c=(-1,16,-1)^{\mathsf T}/54$。插值并从 $w$ 中相减，此时的细误差为 $(1,2,21,4,21,2,1)^{\mathsf T}/108$；末次平滑得
$$
E_2v=(3,24,27,46,27,24,3)^{\mathsf T}/324.
$$

用细网格的差值平方和核对：输入只有两条非零边差，平方和为 $2$；输出的边差依次是 $(3,21,3,19,-19,-3,-21,-3)/324$。在范数平方的比中，公共系数 $\tau_2$ 相消，得到
$$
\frac{\|E_2v\|_{A_2}^2}{\|v\|_{A_2}^2}
=\frac{2(3^2+21^2+3^2+19^2)}{2\cdot 324^2}
=\frac{205}{26244}<\frac19.
$$
因此这次能量范数缩减因子严格小于 $1/3$，并未取到一般上界。

</div>

<div data-mb-solution="ch05-ex05-answer" data-mb-for="ch05-ex05">

**练习 5.5 题解。** $r=Ae$ 且 $A$ 对称正定，故
$$
\|r\|_{A^{-1}}^2=r^{\mathsf T}A^{-1}r=e^{\mathsf T}Ae=\|e\|_A^2.
$$
取 $v=A^{-1}r=e$，由推论 5.4 的证明，$r^{\mathsf T}Br=\langle v,(I-E)v\rangle_A$。$I-E$ 在 $A$ 内积下有标准正交特征基，特征值在 $[2/3,1]$，将 $v$ 在这组基上展开即可得到两边的界。

因此 $\sqrt{r^{\mathsf T}Br}$ 是可计算的等价度量：运行一次循环求 $Br$ 并与 $r$ 点乘，不用先知道精确误差。在本章的设置下，它位于 $\sqrt{2/3}\,\|e\|_A$ 和 $\|e\|_A$ 之间，能对误差下降作有常数控制的衡量。已证的每轮 $1/3$ 收缩直接适用于 $\|e\|_A=\|r\|_{A^{-1}}$；改用 $\|r\|_2$ 时，范数转换涉及 $A$ 的最大、最小特征值，只凭这个估计最多推出系数 $\sqrt{\lambda_{\max}(A)/\lambda_{\min}(A)}/3$，不能把原来的 $1/3$ 不加说明地搬过去。

</div>

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**练习 6.1 题解。** 给中点值 $1$，两个奇节点的加权补值为 $(3/4,1/4)$，即 $P=(3/4,1,1/4)^{\mathsf T}$。两条粗边系数依次为 $1\cdot3/(1+3)=3/4$ 和 $2\cdot6/(2+6)=3/2$，故 $A_{\mathrm c}=9/4$。右端 $(1,0,2)^{\mathsf T}$ 限制为 $P^{\mathsf T}b=3/4+2(1/4)=5/4$，所以 $x_2=5/9$。由奇点方程，$x_1=(1+3x_2)/4=2/3$、$x_3=(2+2x_2)/8=7/18$。确实，
$$
4x_1-3x_2=1,\quad -3x_1+5x_2-2x_3=0,\quad -2x_2+8x_3=2,
$$
分别是三个原方程。奇点带载荷时，最后两个值并不只是 $x_2$ 的调和补值。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**练习 6.2 题解。** 记各边增量为 $\Delta_i$，两端总差为 $\Delta=\sum_i\Delta_i$。由 Cauchy–Schwarz，
$$
\Delta^2=\left(\sum_i\sqrt{a_i}\Delta_i\,a_i^{-1/2}\right)^2
\le\left(\sum_i a_i\Delta_i^2\right)\left(\sum_i a_i^{-1}\right).
$$
令 $\Delta_i=(\Delta/\sum_k a_k^{-1})a_i^{-1}$ 则增量和正确且取等，故得到最小值。给定四条边，阻力和是 $15/8$，各增量为 $(8,4,2,1)/15$，三个内点值为 $8/15,12/15,14/15$。先配成两组，粗系数分别是 $2/3,8/3$，再串联得到 $(3/2+3/8)^{-1}=8/15$，与直接消去三个内点一致。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**练习 6.3 题解。** 由式 (6.2)，取直线中点时，奇点值比 $s_*$ 大或小 $(a-b)\Delta y/[2(a+b)]$。平方损失因而是
$$
\frac{(a-b)^2}{4(a+b)}(\Delta y)^2.
$$
固定 $b=1$ 和 $\Delta y\ne0$，直线插值始终把 $\Delta y/2$ 分给两边，能量为 $(a+1)(\Delta y)^2/4$，随 $a$ 发散。调和延拓将 $\Delta y/(a+1)$ 分给系数为 $a$ 的左边、$a\Delta y/(a+1)$ 分给右边，能量为 $a(\Delta y)^2/(a+1)\to(\Delta y)^2$。因此变化几乎全落在代价较低的右边。若 $\Delta y=0$，两种延拓都没有增量，能量均为零。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**练习 6.4 题解。** 补值是 $a_{2j}y_j/(a_{2j}+a_{2j+1})+a_{2j+1}y_{j+1}/(a_{2j}+a_{2j+1})$。故 $P^{\mathsf T}$ 把奇点单位右端分给左、右粗端的份额依次为 $a_{2j}/(a_{2j}+a_{2j+1})$、$a_{2j+1}/(a_{2j}+a_{2j+1})$；固定边界端不作为粗未知量，所以落在它的份额不进入粗右端。

以从左向右的量 $F_i=a_i(v_{i+1}-v_i)$ 记边通量，奇点方程是 $b_{2j+1}=F_{2j}-F_{2j+1}$。当载荷为零，有公共通量 $F$，两细边的增量和为 $y_{j+1}-y_j=F(a_{2j}^{-1}+a_{2j+1}^{-1})$，即 $F=\widetilde a_j(y_{j+1}-y_j)$，正是用粗边计算得到的量。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**练习 6.5 题解。** 单层消元式 (6.4) 由等价的奇、偶方程得到，所有奇点对角项非零，回填唯一；粗边系数也正，所以下一层可继续。消去直到一个内点之后，直接除以其正标量矩阵；按消元的逆序使用式 (6.4)，每次都恢复那一层的全部原方程。由归纳，最后的细向量就是原解。

每个奇点的消元和回填只牵动它的两个相邻边，故每层工作量至多常数乘这层的内点数。这些内点数的和为 $\sum_{j=1}^L(2^j-1)=2^{L+1}-2-L<2n$，所以总工作量为 $O(n)$；读取全部数据本身也要看线性多个数。高维中同一被消元点可以有两个以上的保留邻点，消去它会把这些邻点之间连出新的矩阵项，原来的局部模板不一定保持，不能再直接用这里的工作量计算。

</div>

## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**练习 7.1 题解。** 三个原对角项依次为 $4,5,8$，奇偶相邻边权为 $3,2$，因此
$$
B=\begin{pmatrix}3/\sqrt{20}\\2/\sqrt{40}\end{pmatrix},\qquad
\sigma^2=9/20+4/40=11/20.
$$
奇点空间中与 $B$ 的这一列垂直的方向，在 $M$ 下为零；另一个奇点方向与唯一偶点方向配对，给 $M$ 的特征值 $\pm\sqrt{11/20}$。所以 $\widehat A=I-M$ 的谱是 $\{1,1-\sqrt{11/20},1+\sqrt{11/20}\}$，每项均严格正。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**练习 7.2 题解。** 在 $C$ 的像上，定理 7.1 的能量恒等式及极化给 $\langle Sr,Sz\rangle_A=\langle r,z\rangle_A/9$。取 $r=Cx,z=Cy$ 并用 $S,C$ 的能量自伴性，在全空间得到 $CS^2C=C/9$。于是
$$
(SCS)^2=SCS^2CS=(SCS)/9 .
$$
$SCS$ 自伴，所以特征值只有 $0$ 或 $1/9$。上面的等距缩放还说明 $S$ 限制在 $C$ 的像上是单射，$\operatorname{rank}(SC)=\operatorname{rank}C$。由于 $(SC)(SC)^*=SCS$（星号取能量伴随），其秩相同，正好是奇点个数。整个 $S$ 的别处即使有核，也不影响这项结论。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**练习 7.3 题解。** 奇点对角项为 $1+\varepsilon$，偶点对角项为 $2$，$B$ 的两个分量都是 $1/\sqrt{2(1+\varepsilon)}$。于是 $\sigma=1/\sqrt{1+\varepsilon}\to1$。对应的 $a=(1-\sigma)/2,\ b=(1+\sigma)/2$ 满足 $ab\to0$。用引理证明中的记号，在这个能量平面取
$$
(U,V)=\left(\frac{\sqrt a\,p}{1-p^2},\frac{\sqrt b\,q}{1-q^2}\right).
$$
分母正，两分量不同时为零。加权 Cauchy–Schwarz 取等，故比值恰为 $\frac{3/2}{1+4ab/3}-1$，随 $\varepsilon\downarrow0$ 趋近 $1/2$。这证实平滑损失不等式的统一常数不能更小，并不声称 V 循环的最终收缩率也取到它的统一界。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**练习 7.4 题解。** 细层二次型非负，归一化取 $\|x\|_A=1$。设 $d=\|CSx\|_A^2$、$z=\|Sx\|_A^2\le1$，正交分解给二次型不超过 $(1-\rho)d+\rho z$。由定理 7.1，$d=\langle SCSx,x\rangle_A\le1/9$，故上界 $\rho+(1-\rho)/9$。由引理 7.2，$d\le(1-z)/2$，故二次型又不超过
$$
(1-\rho)/2+\bigl(\rho-(1-\rho)/2\bigr)z\le\max\{\rho,(1-\rho)/2\}.
$$
两者也界定能量算子范数。$\rho=0$ 时第一条给 $1/9$，优于第二条的 $1/2$；$\rho=1/6$ 时第一条给 $7/27$，优于 $5/12$；$\rho=1/3$ 时第二条给 $1/3$，优于第一条的 $11/27$。第二条较细地利用了平滑损失，这正是统一 V 循环归纳所需的一步。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**练习 7.5 题解。** 写 $p=(1/2,1,1/2)^{\mathsf T}$ 为直线延拓基，沿用算子 $S$ 并记由这条基生成的能量正交粗剩余为 $C_{\rm lin}$。由 $Ax=(\varepsilon,0,\varepsilon)^{\mathsf T}$，
$$
Sx=(\theta,1,\theta)^{\mathsf T},\qquad
\theta=1-\frac{2\varepsilon}{3(1+\varepsilon)} .
$$
逐边算得 $\|x\|_A^2=2\varepsilon$、$\|Sx\|_A^2=2\varepsilon\theta^2+2(1-\theta)^2$、$\|p\|_A^2=(1+\varepsilon)/2$、$\langle p,Sx\rangle_A=\varepsilon\theta+1-\theta$。能量正交去掉 $p$ 方向后的 Rayleigh 商为
$$
\frac{\langle SC_{\rm lin}Sx,x\rangle_A}{\|x\|_A^2}
=\frac{2\varepsilon\theta^2+2(1-\theta)^2
  -(\varepsilon\theta+1-\theta)^2/\bigl((1+\varepsilon)/2\bigr)}{2\varepsilon}.
$$
$\theta\to1$，而 $1-\theta=O(\varepsilon)$，所以后二项在分母除以 $2\varepsilon$ 后趋零，整个商趋 $1$。另一方面，$\|S\|_A\le1$、$\|C_{\rm lin}\|_A\le1$，故范数至多 $1$；夹逼得到所求极限。两种方法都精确求解各自的 Galerkin 粗问题，差别在直线粗空间没给这个低能量方向留下合适的粗表示。

</div>

## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**练习 8.1 题解。** 中心总边权 $d=2+3+6+1=12$。三条粗边 $(1,2),(1,3),(2,3)$ 的权依次为 $1/2,1,3/2$；三条地边依次为 $1/6,1/4,1/2$。当粗值为 $(1,0,-1)$ 时，调和中心值是 $(2\cdot1+3\cdot0+6(-1))/12=-1/3$。原图能量为 $2(4/3)^2+3(1/3)^2+6(2/3)^2+(1/3)^2=20/3$。由粗边和地边直接相加，能量为 $(1/2)\cdot1^2+1\cdot2^2+(3/2)\cdot1^2+(1/6)\cdot1^2+(1/2)\cdot1^2=20/3$。这两个能量相同，虽然后者已经没有中心变量。

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**练习 8.2 题解。** 取端值 $u_0,u_3$，两个中点无注入，于是沿正向的电流 $I=a(u_0-u_1)=b(u_1-u_2)=c(u_2-u_3)$。把三个等式分别除以边权再相加，得 $u_0-u_3=I(a^{-1}+b^{-1}+c^{-1})$。因此端点间新增的导电权为 $(a^{-1}+b^{-1}+c^{-1})^{-1}$。只发生在端点上的其他边不参与这两个中点的调和方程，在上述 Schur 补中原样保留。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**练习 8.3 题解。** 第一条路径经串联后给 $2\cdot6/(2+6)=3/2$，第二条给 $3\cdot3/(3+3)=3/2$。两条合并即保留两点之间的一条权三的粗边。点一接地边仍是权一；于是
$$
S=\begin{pmatrix}4&-3\\-3&3\end{pmatrix}.
$$
两个中点不相连，各自的最小化在固定端值后互不牵扯；顺序也不会影响得到的粗矩阵。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**练习 8.4 题解。** 端点方程是 $w_i(u_i-u_f)=1$、$w_j(u_j-u_f)=-1$。相加后，中心没有流向公共地的净电流；由于地权 $w_0>0$，必有 $u_f=0$。于是 $u_i=1/w_i$、$u_j=-1/w_j$，电阻是 $1/w_i+1/w_j$。约化后
$$
S=\operatorname{diag}(w_i,w_j)-\frac1{w_0+w_i+w_j}
\binom{w_i}{w_j}(w_i,w_j).
$$
向量 $(1/w_i,-1/w_j)^{\mathsf T}$ 与 $(w_i,w_j)^{\mathsf T}$ 的内积为零，故被减的秩一项消失，$S$ 作用的结果仍为源向量 $(1,-1)^{\mathsf T}$，直接核对了电位差。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**练习 8.5 题解。** 内点矩阵 $A=\begin{pmatrix}2&-1\\-1&1\end{pmatrix}$。因此 $D=2$、$B=-1$、$S=1-1/2=1/2$。右端 $f_F=1,f_C=0$，所以转移后的右端是 $0-(-1)(1/2)\cdot1=1/2$，得到粗值 $y=1$。再用 (8.3) 求 $z=(1+y)/2=1$。若忽略载荷转移则解出 $y=0$，无论将它用无源延拓还是有源重建接回，都不是原方程的解。

</div>

## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**练习 9.1 题解。** $D=4$、$S=5-(-2)^2/4=4$，精确延拓的细分量为 $1/2$。由相似块分解，预条件后的两个特征值为 $D/\widetilde D=1/2$ 和 $S/\widetilde S=2$，条件数为 $4$。因为两块都是标量，最佳比较常数分别是 $\alpha_D=\beta_D=2$ 与 $\alpha_S=\beta_S=1/2$，代入 (9.3) 正好取到两个端点。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**练习 9.2 题解。** 细分量从 $1/2$ 改成 $1$，故误差标量 $E=1/2$。由于 $D=S=4$，归一误差 $\epsilon=\sqrt4\,(1/2)/\sqrt4=1/2$。两个特征值为 $(9+\sqrt{17})/8$ 与 $(9-\sqrt{17})/8$，乘积为一，所以条件数为 $(9+\sqrt{17})/(9-\sqrt{17})$。虽然两块求解都精确，但延拓改变后谱不再全为一。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**练习 9.3 题解。** 唯一删边沿两条单位权边走，路径电阻和为二，因此每条保留路径边的额外系数 $2w$，$\Gamma=2w$。取 $x=(1,0,-1)$，地边的能量为零，保留两边能量合计为二，删边原能量为 $4w$。故完整能量等于 $(1+2w)$ 乘保留能量；这是取等的向量。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**练习 9.4 题解。** 两条删边各沿两条单位边绕行，每条路径的系数为 $2\varepsilon$。边 $2$–$3$ 两条路径都经过，额外系数为 $4\varepsilon$；两端的链边各只经过一次，额外系数为 $2\varepsilon$。地边不经过，故 $\Gamma=4\varepsilon$。由命题 9.3，$\widetilde S\preceq S\preceq(1+4\varepsilon)\widetilde S$；精确细块和延拓令细谱固定为一，粗谱落在 $[1,1+4\varepsilon]$，从而总条件数不超过 $1+4\varepsilon$。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**练习 9.5 题解。** 这里 $D=1$、$S=\delta^2$，理想延拓细分量为零，故普通误差就是 $\sqrt\delta\to0$。能量归一却得到 $\epsilon=\sqrt\delta/\delta=\delta^{-1/2}\to\infty$。由 (9.4)，$\lambda_+(\epsilon)\ge1+\epsilon^2$；它和倒数分别为预条件矩阵的两端特征值，故条件数至少为 $(1+\delta^{-1})^2\to\infty$。粗块中这个方向的原始能量很小，绝对值很小的细误差仍会压过它。

</div>


## 第十章

<div data-mb-solution="ch10-ex01-answer" data-mb-for="ch10-ex01">

**解。** 三内点的第一横向模态特征值为 $2-\sqrt2$，第二纵向模态特征值是 $2$。所以（10.2）中的归一化分数为 $(2-\sqrt2+1/4)/(9/4)$。代入 $\omega=2/3$，得到每步因子 $1/3+8\sqrt2/27$。由于粗校正恒等，该模态在前后各一次时被乘 $(1/3+8\sqrt2/27)^2$。而整行松弛的分数为 $1$，同样两步后乘 $1/9$。

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

**解。** 绝对值是关于 $t$ 的凸函数，最大值在区间端点。因为 $1-\omega\ge0$，当 $\omega\le1/2$，最大端点值是 $1-\omega$；当 $1/2\le\omega\le1$，比较递减的 $1-\omega$ 与递增的 $2\omega-1$。它们在 $\omega=2/3$ 处相等，给最小值 $1/3$。这只是给定的纯高频区间上的松弛最坏因子。完整两网格还包含其他模态及粗校正，不由这个极小化决定最优权重。

</div>

<div data-mb-solution="ch10-ex03-answer" data-mb-for="ch10-ex03">

**解。** 插值后每条粗边由两条细边组成，两条细边的势差各为粗边的一半，故同样的能量内积变成半倍，得到 $P_x^{\mathsf T}T_{n_x}P_x=T_{m_x-1}/2$。每个插值基的自内积是 $1^2+2(1/2)^2=3/2$，相邻两个基的公共奇点贡献 $1/4$，其余互不重叠。因此 $M_x=\operatorname{tridiag}(1/4,3/2,1/4)=2I-T_{m_x-1}/4$。纵向两式同理。代入积矩阵得
$$
A_{\mathrm c}=\tfrac12 T_{m_x-1}\otimes M_y+\tfrac{\varepsilon}{2}M_x\otimes T_{m_y-1}.
$$
一条斜对角对应横、纵索引都相邻，每项各取一个非对角元，故其系数为 $-1/8-\varepsilon/8$。

</div>

<div data-mb-solution="ch10-ex04-answer" data-mb-for="ch10-ex04">

**解。** 将单步因子写为 $1-\delta_m$，其中
$$
\delta_m=\omega\,\frac{4\sin^2(\pi/(4m))+2m^{-2}}{2(1+m^{-2})}.
$$
由 $2x/\pi\le\sin x\le x$ 在 $0\le x\le\pi/2$ 上成立，正数 $\delta_m$ 与 $m^{-2}$ 同阶，且趋于零。能量范数乘的是 $(1-\delta_m)^k$，所以最少步数为 $\left\lceil\log2/[-\log(1-\delta_m)]\right\rceil$。积分 $\int_0^{\delta_m}(1-t)^{-1}dt$ 表明 $-\log(1-\delta_m)$ 与 $\delta_m$ 同阶，故最少步数为 $\Theta(m^2)$。

</div>

<div data-mb-solution="ch10-ex05-answer" data-mb-for="ch10-ex05">

**解。** 写 $\vartheta=k\pi/(2m_x)$。在粗内点 $i$，转置限制给
$$
\sin(2i\vartheta)+\tfrac12\sin((2i-1)\vartheta)+\tfrac12\sin((2i+1)\vartheta)
 =(1+\cos\vartheta)\sin(2i\vartheta).
$$
故 $k=1$ 时非零，$k=m_x$ 时为零。半粗化之后纵向不作限制，且两个积模态都是 $A$ 的非零特征值的特征向量，所以粗残差是否为零由刚才的横向限制决定。后一模态有 $\lambda_{n_x,m_x}=2$，归一化特征值 $(2+\varepsilon\lambda_{n_y,1})/[2(1+\varepsilon)]$ 在 $[1/2,1]$ 内，对 $0<\omega\le1$ 单步逐点松弛因子至多 $1-\omega/2$，不会随各向异性趋于一。

</div>

## 第十一章

<div data-mb-solution="ch11-ex01-answer" data-mb-for="ch11-ex01">

**解。** 第一次得 $a_{L-1}=1/2-1=-1/2$、$b_{L-1}=8$；第二次得 $a_{L-2}=-1/4-2=-9/4$、$b_{L-2}=16$。若 $b_L>0$，各层 $b_\ell$ 都正，记 $r_p=a_{L-p}/b_{L-p}$，则 $r_{p+1}=r_p/4-1/8$。其不动点为 $-1/6$，且 $r_{p+1}+1/6=(r_p+1/6)/4$。因此
$$
r_p=4^{-p}(a_L/b_L+1/6)-1/6 .
$$

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

**解。** 这里 $d=2b/3$。若 $T$ 在某模态的特征值是 $t$，则平滑乘子为 $1-(b-bt/6)/(2d)=1/4+t/8$，在 $(1/4,3/4)$ 内。最高一维特征值 $4\sin^2(n\pi/[2(n+1)])$ 随内点数 $n\to\infty$ 趋于 $4$，使该模态的乘子趋于 $3/4$。由于正弦模态在 $A$ 能量内积里正交，能量算子范数就是这些正乘子的最大值。

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

**解。** 纵向只有一个特征值 $2$，所以 $A=T_3+2I$，对角为 $4$、邻对角为 $-1$，而 $S=I-A/8$。前平滑给 $Su=(1/8,1/2,1/8)^{\mathsf T}$。粗延拓列 $P=(1/2,1,1/2)^{\mathsf T}$，有 $AP=(1,3,1)^{\mathsf T}$、$P^{\mathsf T}AP=4$。粗误差坐标为 $QSu=(AP)^{\mathsf T}Su/4=7/16$。故 $CSu=(-3/32,1/16,-3/32)^{\mathsf T}$，再平滑得
$$
E_1u=(-5,1,-5)^{\mathsf T}/128 .
$$
由 $z^{\mathsf T}Az=4\sum_i z_i^2-2(z_1z_2+z_2z_3)$，末能量平方为 $224/128^2=7/512$，而初能量平方为 $4$，比值为 $7/2048$。

</div>

<div data-mb-solution="ch11-ex04-answer" data-mb-for="ch11-ex04">

**解。** 一次 V 循环每层各访问一次，计工为
$$
n_y\sum_{\ell=0}^L(2^{\ell+1}-1)
 =n_y(2^{L+2}-L-3)=n_y(2n_L-L-1).
$$
所以虽保留了整个纵向维度，横向每层约减半已经足以控制总和。这里 $n_L$ 是最细横向长度；底层横向只有一个点，纵向的余下方程是一个三对角系统，和假定的线性工作量一致。

</div>

<div data-mb-solution="ch11-ex05-answer" data-mb-for="ch11-ex05">

**解。** 为简记省略 $\ell$。因 $E^{\mathsf T}A=AE$，有 $A^{-1}(I-E^{\mathsf T})=(I-E)A^{-1}$，于是 $B=B^{\mathsf T}$。令 $v=A^{-1}r$ 对非零 $r$，则 $r^{\mathsf T}Br=\langle v,(I-E)v\rangle_A\ge\|v\|_A^2/9>0$。故 $B$ 正定。$BA=I-E$ 的特征值在 $[1/9,1]$，与 $B^{1/2}AB^{1/2}$ 相似；后者对称正定，谱条件数至多 $9$。迭代的残差向量遵循 $r_{\rm new}=AEA^{-1}r$。能量误差的 $8/9$ 界等价于残差在 $A^{-1}$ 范数中的界，而没有给出 $AEA^{-1}$ 的普通欧氏算子范数界；条件数 $9$ 则是对称预条件后的谱端点比，不是任何残差的直接收缩比。

</div>

## 第十二章

<div data-mb-solution="ch12-ex01-answer" data-mb-for="ch12-ex01">

**习题 12.1 解。** 两个局部矩阵都是标量 $2$，故 $B=I/2$，特征值都是 $1/2$。$A$ 的同向、反向坐标模态有特征值 $1,3$，故 $BA$ 的特征值为 $1/2,3/2$。在 (12.2) 中，能量代价为 $2(u_1^2+u_2^2)$（这里 $u_1,u_2$ 是标量坐标）。对比整体能量在这两个模态上的商，最佳分解常数是 $C=2$，最佳合并常数是 $M=3/2$。区间端点都取到，令两个端点的更新乘子等幅反号，得 $\tau=2/(1/2+3/2)=1$，收缩因子 $1/2$。

</div>

<div data-mb-solution="ch12-ex02-answer" data-mb-for="ch12-ex02">

**习题 12.2 解。** 对向量 $(x,y)$，垂直份为 $(0,y)$，两份水平相加应为 $(x,0)$。令第一份水平为 $(s,0)$，第三份为 $(x-s,0)$，代价为
$$
 s^2+(x-s)^2+y^2=2(s-x/2)^2+x^2/2+y^2 .
$$
最小值为 $x^2/2+y^2$，且两个水平分量平分 $x$。因此 $B^{-1}=\operatorname{diag}(1/2,1)$、$BA=\operatorname{diag}(2,1)$。未加重复空间前 $BA=I$；重复方向把最大特征值抬高，却没有改善最小特征值。

</div>

<div data-mb-solution="ch12-ex03-answer" data-mb-for="ch12-ex03">

**习题 12.3 解。** 用分块矩阵 $D_w=\operatorname{diag}(w_1^{-1}A_1,\ldots,w_m^{-1}A_m)$ 代替原来的 $D$，则 $RD_w^{-1}R^{\mathsf T}=B_w$。约束仍是 $Rw=u$，最小者是 $D_w^{-1}R^{\mathsf T}B_w^{-1}u$；与 $\ker R$ 在 $D_w$ 能量中正交，因此最小能量如所求。对上一题选 $w_1=w_3=1/2,\ w_2=1$，两个水平投影的权重合为一，垂直方向也正好为一，所以 $B_wA=I$。

</div>

<div data-mb-solution="ch12-ex04-answer" data-mb-for="ch12-ex04">

**习题 12.4 解。** 若一条边不接触第 $i$ 个局部集合，该边上局部差 $\Delta_e u_i=u_i(x_e)-u_i(y_e)$ 为零，接地端也按固定的零值计。故每条边上只有至多 $k$ 项参与求和，Cauchy–Schwarz 给
$$
 \left|\Delta_e\sum_i u_i\right|^2\le k\sum_i|\Delta_e u_i|^2.
$$
乘上 $c_e$ 并对边求和，即得 $a(\sum_i u_i,\sum_i u_i)\le k\sum_i a(u_i,u_i)$，所以可用 $M=k$。这是上界；其中没有证出与边权无关的分解常数 $C$，而且要想叫作全空间预条件器，仍需局部空间张成全空间。

</div>

<div data-mb-solution="ch12-ex05-answer" data-mb-for="ch12-ex05">

**习题 12.5 解。** 内部点按 $j=1,\ldots,n$ 编号，左右端为 $0,n+1$。单点局部矩阵是 $2$，故 $B=I/2$。令 $\theta=\pi/(n+1)$，正弦向量第 $j$ 个分量取 $\sin(kj\theta)$；由邻点和公式，$BA$ 的特征值为 $1-\cos(k\theta)$，其中 $k=1,\ldots,n$。它们互异，所以正弦向量确实给出全组模态。最小值是 $1-\cos\theta\to0$。加入第一模态上的 $A$-正交投影只把第一特征值移成 $2-\cos\theta$；第二方向 $1-\cos(2\theta)$ 保持不变，且在 $n$ 足够大时它就是最小值，仍趋零。只增加这一个粗方向，并没有处理越来越多的低频误差。

</div>

## 第十三章

<div data-mb-solution="ch13-ex01-answer" data-mb-for="ch13-ex01">

**习题 13.1 解。** 记 $c=\cos\theta,s=\sin\theta>0$。去掉水平向后，误差 $(x,y)$ 只剩 $(0,y)$；再投影到斜线的正交补（单位方向 $(-s,c)$），便得到 $cy(-s,c)$，故 $\|E\|_2=c$。另一方面，$(x,y)$ 的唯一分解中，斜线分量为 $(y/s)(c,s)$，其水平投影长为 $|cy/s|$。$c_*$ 的被优化项为 $c^2y^2/s^2$，在单位圆上最大为 $c^2/s^2$。代回 (13.2)，$1-(1+c^2/s^2)^{-1}=1-s^2=c^2$，与直接计算相合。

</div>

<div data-mb-solution="ch13-ex02-answer" data-mb-for="ch13-ex02">

**习题 13.2 解。** 对 $X,Y,D$，前两步已经归零，故误差矩阵为零。对 $X,D,Y$，$(x,y)\mapsto(0,y)\mapsto(-y/2,y/2)\mapsto(-y/2,0)$。对 $Y,D,X$，$(x,y)\mapsto(x,0)\mapsto(x/2,-x/2)\mapsto(0,-x/2)$。因此三个误差矩阵依次是
$$
 0,\qquad \begin{pmatrix}0&-1/2\\0&0\end{pmatrix},\qquad
 \begin{pmatrix}0&0\\-1/2&0\end{pmatrix}.
$$
后二者互为转置，范数均为 $1/2$；这印证了反序的范数不变，但映射本身不必相同。

</div>

<div data-mb-solution="ch13-ex03-answer" data-mb-for="ch13-ex03">

**习题 13.3 解。** 任意向量的正交分量正好是各 $Q_i u$，相加为 $u$。依次去掉各分量，不会恢复已去掉的正交分量，所以 $E=0$。同一个分解也使每个 $Q_i\sum_{j>i}v_j=0$，故 $c_*=0$。至于连续重复某个空间，误差因子满足 $(I-Q_i)^2=I-Q_i$，可以直接消去一个因子；加性求和却多放了一个 $Q_i$。例如 $A=I$ 时两坐标轴原来给 $BA=I$，重复水平轴后变为 $\operatorname{diag}(2,1)$。

</div>

<div data-mb-solution="ch13-ex04-answer" data-mb-for="ch13-ex04">

**习题 13.4 解。** 每个因子 $I-Q_i$ 自伴，故反序一轮是 $E^*$。先顺再逆得到 $E^*E$，它是非负自伴，且 $\|E^*E\|_A=\|E\|_A^2$；两遍都顺序则为 $E^2$，一般不相同。由上一题，顺序 $X,D,Y$ 得
$$
 E^*E=\operatorname{diag}(0,1/4),\qquad E^2=0 .
$$
特别地，$E$ 的两个普通特征值均为零，其最大奇异值却为 $1/2$；一轮能量范数由奇异值度量，不能从谱半径零判断这一轮就已消灭所有误差。

</div>

<div data-mb-solution="ch13-ex05-answer" data-mb-for="ch13-ex05">

**习题 13.5 解。** 令 $N_i^+=\{j>i:V_i\not\perp_A V_j\}$。其余的 $v_j$ 会被 $Q_i$ 消掉。由于投影不放大能量，Cauchy–Schwarz 给
$$
 \left\|Q_i\sum_{j>i}v_j\right\|_A^2
 \le d_+\sum_{j\in N_i^+}\|v_j\|_A^2.
$$
对 $i$ 求和时，每个 $j$ 至多计入 $d_-$ 次，总和不超过 $d_+d_-\sum_j\|v_j\|_A^2$。对单位 $u$ 选一份代价至多 $C$ 的分解，取最小再取上确界便得 $c_*\le Cd_+d_-$。用 (13.2) 得 $\|E\|_A\le\sqrt{Cd_+d_-/(1+Cd_+d_-)}$；若两个计数中有一个是零，界正确退化为零。

</div>

## 第十四章

<div data-mb-solution="ch14-ex01-answer" data-mb-for="ch14-ex01">

**解。** 这里 $t(\lambda)=2-\lambda$、$t_0=2$，所以 $p_2(\lambda)=[2(2-\lambda)^2-1]/7$。在 $\lambda=1,2,3$ 分别取 $1/7,-1/7,1/7$，这是窗的两个端点和中点；其余窗内点的绝对值不超过 $1/7$。在 $\lambda=5$，$p_2(5)=(18-1)/7=17/7$，这个遗漏的高模态反而被放大。

</div>

<div data-mb-solution="ch14-ex02-answer" data-mb-for="ch14-ex02">

**解。** $\sqrt{b/a}=2$，故 $q=1/3$，$\rho_m=2/(3^m+3^{-m})$ 随 $m$ 下降。$\rho_3=27/365>1/20$，$\rho_4=81/3281<1/20$，故最少四次。最优一次多项式的高窗倍率为 $\rho_1=(4-1)/(4+1)=3/5$。固定它反复相乘在窗端刚好给 $(3/5)^m$，第五次 $243/3125>1/20$、第六次 $729/15625<1/20$，故至少六次。

</div>

<div data-mb-solution="ch14-ex03-answer" data-mb-for="ch14-ex03">

**解。** $t_0=2,\ \alpha=1$，故 $x_1=(1/2,3/2)^\mathsf T$，$r_1=(1/2,-3/2)^\mathsf T$。用 $T_1(2)=2,T_2(2)=7$，得到 $u_1=4/7,v_1=1/7$。于是
$$
x_2=(1/2,3/2)^\mathsf T+\tfrac17(1/2,3/2)^\mathsf T
 +\tfrac47(1/2,-3/2)^\mathsf T=(6/7,6/7)^\mathsf T.
$$
真实解为 $(1,1)^\mathsf T$，两个特征值恰在窗端，$p_2(1)=p_2(3)=1/7$，故直接算 $p_2(H)e_0=(1/7,1/7)^\mathsf T$，和递推一致。

</div>

<div data-mb-solution="ch14-ex04-answer" data-mb-for="ch14-ex04">

**解。** 仍用习题 14.1 的多项式，第一方向因子为 $p_2(1/4)=[2(7/4)^2-1]/7=41/56$，第二方向为 $p_2(2)=-1/7$。能量正交的两个方向各按该因子缩放，故全空间的算子范数为 $41/56$，比仅管高窗的 $1/7$ 大。固定多项式时 $p_m(\lambda)\to p_m(0)=1$，可见若低特征值趋零，不可能用某个统一地小于 $1$ 的平滑因子包住这族低谱。

</div>

<div data-mb-solution="ch14-ex05-answer" data-mb-for="ch14-ex05">

**解。** $p(\lambda)=(1-\lambda)(1-\lambda/3)$ 满足正规化，在 $1,3$ 同时为零；谱定理给 $p(H)=0$。但在闭区间 $[1,3]$，它在中点 $2$ 取 $-1/3$，其它点的绝对值不超过 $1/3$（两端为零，二次式在那里取极小）。切比雪夫二次多项式的连续最坏倍率是 $1/7<1/3$。一个解的是两个已知谱点的消除问题，一个解的是整个窗口的最坏误差问题，并不矛盾。

</div>

## 第十五章

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

**解。** 这是 $\theta=\pi/6$ 的情形，故 $\eta=1/2$。一次切比雪夫 $p_1(\lambda)=1-\lambda/2$，窗上 $\rho=1/2$。以 $\tau=1$ 给出的统一界为 $1/4+(1-1/4)(1/4)=7/16$。实际 $s_L=3/4$、$s_F=-1/2$，所以 (15.5) 给 $ (1/4)(9/16)+(3/4)(1/4)=21/64$，小于统一界。差异来自低窗实际这个点的倍率并没有达到 $1$。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

**解。** 低谱空间为两个坐标轴的张成，粗空间只有一维。$u=e_1-e_2$ 正交于粗空间，且在低谱空间，所以 $CP_Lu=u$，得 $\eta=1$。一次窗平滑乘子为 $1-\lambda/2$，在 $1/4$ 上等于 $7/8$。粗校正不改 $u$，前后各一次合成倍率为 $(7/8)^2=49/64$。当共同低特征值趋于 $0$ 时，这个确实未被抓住的方向的倍率趋于 $1$；不是多报一个高谱常数就能消除它。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

**解。** $H=\operatorname{diag}(1/2,2)$。取 $U=e_1/2$、$V=(1,1)^\mathsf T/\sqrt5$ 做能量单位基，则 $V^\mathsf TAU=2/\sqrt5$，所以 $\eta^2=1-4/5=1/5$。$\rho=1/7$、$\tau=1$，(15.4) 上界是 $1/49+(48/49)(1/5)=53/245$。转到欧氏坐标 $x\mapsto A^{1/2}x$ 后，粗向量是 $(2,1)^\mathsf T/\sqrt5$，补方向的两坐标平方为 $1/5,4/5$。$p_2(1/2)=1/2$、$p_2(2)=-1/7$，故真实范数为
$$
(1/5)(1/2)^2+(4/5)(1/7)^2=13/196 .
$$
欧氏坐标中的粗向量必须先经过 $A^{1/2}$ 变换；直接用原粗向量的欧氏角会得到不同答案。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

**解。** 所要求的上界不超过 $(1/9)+(8/9)\rho_m^2$，要使它 $\le1/5$，需 $\rho_m^2\le1/10$。从习题 14.2 的窗口值可得 $\rho_1=3/5$ 不够，$\rho_2=9/41$ 已足够，所以这里的保证需要前后各两步。将实际 $\rho_2$ 代入得到 $q\le 2329/15129$，可报条件数界 $15129/12800$。若只保留目标界 $q\le1/5$，则仍有较粗保证 $5/4$。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

**解。** $C=\tfrac12\begin{pmatrix}1&-1\\-1&1\end{pmatrix}$，故
$$
CS=\tfrac1{10}\begin{pmatrix}4&-1\\-4&1\end{pmatrix},\qquad
SCS=\tfrac1{50}\begin{pmatrix}16&-4\\-4&1\end{pmatrix}.
$$
$CS$ 不是对称矩阵，所以 $I-CS$ 也不是对称正定；这一轮的误差范数事实上是 $\sqrt{17/50}<1$，因为 $(CS)^\mathsf T CS=SCS$。后者是秩一半正定，非零特征值为 $17/50$，故 $I-SCS$ 对称，特征值 $1$ 和 $33/50$ 均正。仅有误差收缩不能替代对称性这一独立要求。

</div>

## 第十六章

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

**16.1。** $t=(1-\cos(\pi/4))/2=(2-\sqrt2)/4$，所以两个特征值为 $2-\sqrt2$ 与 $2+\sqrt2$。插值列为 $\sqrt2(1-t,t)^{\mathsf T}$。因此粗特征值由 $P^\ast AP$ 得 $2[4t(1-t)^2+4(1-t)t^2]=8t(1-t)=1$，因为 $t(1-t)=1/8$。粗网格频率为 $\pi/2$，按 $\tfrac12 A_M$ 也给 $\tfrac12(2-2\cos(\pi/2))=1$。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

**16.2。** 奇数点 $2k+1$ 的插值值是两邻偶数点的平均，所以 $(APv)_{2k+1}=0$。偶数点处
$$
(APv)_{2k}=2v_k-\tfrac12(v_{k-1}+v_k)-\tfrac12(v_k+v_{k+1})
=\tfrac12(2v_k-v_{k-1}-v_{k+1}).
$$
$P^\ast$ 在第 $k$ 个粗坐标取第 $2k$ 个细值，加相邻两个奇数点细值的一半；后两值这里都为零，故恰得到上式。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

**16.3。** 频率编号按 $(\ell,\ell+4)$ 配对，即 $\{0,4\},\{1,5\},\{2,6\},\{3,7\}$。零编号是常数波；编号四在细网格为 $(-1)^j$ 的交替波，其总和为零，仍属于误差空间。粗常数插值只产生细常数，并不能产生交替波。所以删去常数后，还留下这对中的一个方向，而非整对消失。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

**16.4。** 略去共同尺度，$p=(3/4,1/4)^{\mathsf T}$，$A_t=\operatorname{diag}(1,3)$，故 $p^\ast A_t=(3/4,3/4)$、$p^\ast A_t p=3/4$。因而
$$
C_t=I-\frac{p p^\ast A_t}{p^\ast A_t p}
=\begin{pmatrix}1/4&-3/4\\-1/4&3/4\end{pmatrix}.
$$
直接乘得 $C_t^2=C_t$，而 $A_t C_t=\begin{pmatrix}1/4&-3/4\\-3/4&9/4\end{pmatrix}$ 对称，故它在能量内积中自伴。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

**16.5。** 略去 $\sqrt2$，$p=(1-t,t)^{\mathsf T}$，乘上能量特征值后 $p^\ast A_t=(4t(1-t),4t(1-t))$，所以其在 $(1,-1)$ 上的值为零，粗网格右端也为零。对应能量坐标为 $(2\sqrt t,-2\sqrt{1-t})$，正是 $-2r_t$。这说明不可见并不要求该误差仅由高频组成。

</div>

## 第十七章

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

**17.1。** 若 $\omega=1/2$，两个端点分别为 $0$、$1/4$，最大来自 $|\,\theta\,|=\pi/2$ 对，交替波已被松弛完全消掉。若 $\omega=3/4$，两个端点为 $1/4$、$1/16$，最大来自交替波。两种情况下算子范数皆为 $1/4$，比 $\omega=2/3$ 的统一 $1/9$ 大。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

**17.2。** 没有松弛时误差只乘能量正交投影 $C$。它在粗插值方向为零，却对每个非零配对的 $r_t$ 方向及交替波恒等；这些方向确实存在且有正能量。故范数为一，粗校正不能把这部分误差压低。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

**17.3。** $t=\sin^2(\pi/6)=1/4$，故 $s_0=1-4t/3=2/3$，$s_1=-1/3+4t/3=0$。式 (17.2) 给 $t(2/3)^2=1/9$。后一倍率为零只消掉高频坐标；$r_t$ 的低频坐标还具有模 $\sqrt t=1/2$，前后松弛都没有消掉它。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

**17.4。** 配对中 $CS_\omega=r_t(r_t^\ast S_\omega)$，两个因子的欧氏范数分别为 $1$、$\|S_\omega r_t\|$，故矩阵范数就是平方根。在交替波上范数为 $|1-2\omega|$，也等于相应边界值的平方根。因此 $\omega=2/3$ 时所有块给 $1/3$ 而不是 $1/9$；多加一次后松弛才得到平衡块。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

**17.5。** 令 $g(t)=t(1-\tfrac43t)^{2\nu}$，微分得
$$
g'(t)=(1-\tfrac43t)^{2\nu-1}
      [1-\tfrac43(2\nu+1)t].
$$
所以最大点 $t_\nu=3/[4(2\nu+1)]$，最大值为 $t_\nu(2\nu/(2\nu+1))^{2\nu}\sim3/(8e\nu)$。固定网格只有有限多个 $t$；最小正 $t$ 有正下界，故各非零配对的两个倍率的绝对值均不超过某个依赖网格、严格小于一的数，交替波也是如此。因而固定网格有指数衰减，而统一估计中恰允许最大点随 $\nu$ 向零移动。

</div>

## 第十八章

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

**18.1 解。** 四条边阻力为 $1,1/3,1/2,1/6$，累积坐标依次为
$$
 r_0=0,\quad r_1=1,\quad r_2=4/3,\quad r_3=11/6,\quad r_4=2 .
$$
第一层唯一中点是二，其左、右阻力长度为 $4/3,2/3$，所以粗层帽在三个内点的值为 $(3/4,1,1/4)^{\mathsf T}$，能量为 $3/4+3/2=9/4$。第二层两只帽的中点分别为一和三，内点向量为 $(1,0,0)^{\mathsf T}$ 与 $(0,0,1)^{\mathsf T}$；它们的能量分别为 $1+3=4$ 及 $2+6=8$。三个向量正好构成定理18.1 的加权正交基。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

**18.2 解。** 在根层，偏差就是粗点值二。左细点的旧层补值为 $(3/4)\cdot2=3/2$，右细点为 $(1/4)\cdot2=1/2$，故其偏差分别为 $1-3/2=-1/2$、$3-1/2=5/2$。层次能量和是
$$
 \frac94\cdot2^2+4\cdot(-1/2)^2+8\cdot(5/2)^2=9+1+50=60.
$$
另一方面，按原始内点及两端零值，四条边增量依次为 $1,1,1,-3$，原能量为 $1\cdot1^2+3\cdot1^2+2\cdot1^2+6\cdot(-3)^2=60$，完全一致。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

**18.3 解。** 此时 $J=3$，任意边的阻力为一。第 $\ell$ 层的半支撑长度为 $2^{3-\ell}$，左右阻力长度也等于这一数值。因此
$$
 \alpha_\ell=2/2^{3-\ell},\qquad
 \begin{array}{c|ccc}
 \ell&1&2&3\\\hline
 \alpha_\ell&1/2&1&2\\
 \text{帽函数个数}&1&2&4
 \end{array}
$$
三个层共有 $1+2+4=7$ 个函数，等于 $n-1$ 个内点的维数。由于各层能量不同，直接比较未归一化系数的平方不能代替能量比较。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

**18.4 解。** 假设另一补值为 $w$，其在第 $k$ 层节点上与 $v$ 一样。令 $z=w-I_kv$，它在第 $k$ 层节点全部为零。在该层相邻节点间，$I_kv$ 的阻力坐标斜率为常数 $s$，所以其与 $z$ 的该区间能量内积为 $s$ 乘 $z$ 两端差，恰为零。对区间求和，得 $\langle I_kv,z\rangle_A=0$。于是
$$
 \|w\|_A^2=\|I_kv\|_A^2+\|w-I_kv\|_A^2 .
$$
因此多出的能量正是 $\|w-I_kv\|_A^2$，由正定性知只有 $w=I_kv$ 时为零。这里固定的是粗节点插值条件，与正文定理 18.2 在粗空间里最小化逼近误差是相关但不同的两个最小化问题。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

**18.5 解。** 改用编号线性粗帽 $u=(1/2,1,1/2)$，其四条边增量为 $(1/2,1/2,-1/2,-1/2)$；左细帽 $v=(1,0,0)$ 的边增量为 $(1,-1,0,0)$。代入能量内积，
$$
 \langle u,v\rangle_A=1\cdot\tfrac12\cdot1
       +3\cdot\tfrac12\cdot(-1)=-1\ne0 .
$$
对照调和粗帽 $(3/4,1,1/4)$，其前两边增量为 $3/4,1/4$，对应内积为 $3/4-3/4=0$。正交性确实依赖于与边权匹配的补值，而非仅由支撑大小决定。

</div>

## 第十九章

<div data-mb-solution="ch19-ex01-answer" data-mb-for="ch19-ex01">

**19.1 解。** 由习题 18.1，$R=2$ 且三个内部阻力坐标为 $1,4/3,11/6$，代入 (19.3) 得
$$
 G=\begin{pmatrix}
 1/2&1/3&1/12\\
 1/3&4/9&1/9\\
 1/12&1/9&11/72
 \end{pmatrix}.
$$
原矩阵为 $A=\begin{pmatrix}4&-3&0\\-3&5&-2\\0&-2&8\end{pmatrix}$。第二列的核对是
$$
 A\begin{pmatrix}1/3\\4/9\\1/9\end{pmatrix}
 =\begin{pmatrix}
 4/3-12/9\\-1+20/9-2/9\\-8/9+8/9
 \end{pmatrix}
 =\begin{pmatrix}0\\1\\0\end{pmatrix}.
$$

</div>

<div data-mb-solution="ch19-ex02-answer" data-mb-for="ch19-ex02">

**19.2 解。** 帽函数能量乘积为 $(9/4)\cdot4\cdot8=72$；又边权乘积为 $1\cdot3\cdot2\cdot6=36$，总阻力为二，所以 $R\prod_i a_i=2\cdot36=72$。直接从习题 19.1 的矩阵展开第一行，
$$
 \det A=4(5\cdot8-4)-9\cdot8=144-72=72.
$$
三种计算相互一致，分别来自层次正交、二叉阻力长度约分及原矩阵的行列式。

</div>

<div data-mb-solution="ch19-ex03-answer" data-mb-for="ch19-ex03">

**19.3 解。** $f$ 仅在中点二为一，故与粗帽的普通点积为一，与两细帽的普通点积均为零。由逆矩阵秩一和，粗系数为 $1/(9/4)=4/9$，两个细系数均为零。于是
$$
 u=\frac49(3/4,1,1/4)^{\mathsf T}
    =(1/3,4/9,1/9)^{\mathsf T}.
$$
它恰是习题 19.1 的格林矩阵第二列。这说明该右端的解不需要任何细层偏差，正好是一个粗调和帽分量。

</div>

<div data-mb-solution="ch19-ex04-answer" data-mb-for="ch19-ex04">

**19.4 解。** 令粗点值为 $U_2$，其就是粗层偏差，所以方差为 $1/(9/4)=4/9$。左右细层偏差独立于粗层，方差分别为 $1/4,1/8$，且彼此独立。因此
$$
 \mathbb E[U_1\mid U_2]=\frac34U_2,\quad
 \operatorname{Var}(U_1\mid U_2)=\frac14,
 \qquad
 \mathbb E[U_3\mid U_2]=\frac14U_2,\quad
 \operatorname{Var}(U_3\mid U_2)=\frac18 .
$$
条件于粗点，两细点独立；但无条件时共享粗点偏差，所以
$$
 \operatorname{Cov}(U_1,U_3)=\frac34\cdot\frac14\cdot\frac49=\frac1{12}.
$$
这也正是格林矩阵的第 $(1,3)$ 项，体现了粗层的公共随机贡献。

</div>

<div data-mb-solution="ch19-ex05-answer" data-mb-for="ch19-ex05">

**19.5 解。** 对内点 $i,j$，有 $0<r_{\min(i,j)}\le r_{\max(i,j)}<R$，故 (19.3) 的两个分子因子均为正，协方差 $\sigma^2G_{ij}>0$；若包含固定边界节点，其协方差为零，仍非负。在 $\sigma=1$ 时，节点方差是
$$
 G_{ii}=\frac{r_i(R-r_i)}R
       =\frac R4-\frac{(r_i-R/2)^2}{R}\le\frac R4.
$$
取四条边权为 $(1,3,6,2)$，则各阻力为 $1,1/3,1/6,1/2$，总阻力 $R=2$。编号一的节点有 $r_1=1=R/2$，虽不在编号中点二，仍有方差 $R/4=1/2$。因此最大方差的位置由阻力均分决定，而不由网格编号居中决定。

</div>

## 第二十章

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

**20.1 解。** 两点块的加权最小误差为
$$
 \frac{d_1d_2}{d_1+d_2}(u_1-u_2)^2
 =\frac{15}{8}(u_1-u_2)^2.
$$
块内能量为 $2(u_1-u_2)^2$。当两值不同，二者比值固定为 $15/16$，相等时均为零。所以局部最优常数恰为 $15/16$，不能再降低。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

**20.2 解。** 三个点的 $d_i$ 都为二，$d_Q=6$，各对路径阻力为 $R_{12}=1,R_{23}=1,R_{13}=2$。因此
$$
 C_Q=\frac{4(1+1+2)}6=\frac83.
$$
精确加权常数可由平均补空间上的最小广义特征值求得。内部 Laplacian 的谱为 $0,1,3$，$D_Q=2I$，所以广义谱为 $0,1/2,3/2$。将 $u$ 减去其常数平均后，剩余最低谱为 $1/2$，故 $\min_s\|u-s\mathbf 1\|_{D_Q}^2\le2 u^{\mathsf T}L_Q u$，在特征值 $1/2$ 的方向取等。这说明真实最优常数为二，小于路径上界 $8/3$。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

**20.3 解。** $D=2I$，块内边权为一，例20.2 给最佳块常数 $K=2\cdot2/(4\cdot1)=1$。取 $\omega=1/2$，(20.4) 的收缩上界是 $1-1/2=1/2$。粗空间由 $(1,1)^{\mathsf T}$ 张成；矩阵 $A$ 在该方向与反对称方向 $(1,-1)^{\mathsf T}$ 上的特征值分别为一和三，所以二方向 $A$ 正交。粗补空间就是反对称方向，而平滑矩阵 $S=I-A/4$ 在反对称方向乘 $1-3/4=1/4$。粗修正将常数方向完全消去，前后各一次平滑，反对称误差乘 $(1/4)^2=1/16$。因此真实能量诱导算子范数 $\|E\|_A=1/16$，比证书严格小。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

**20.4 解。** 两点间没有内边，块内能量对于任何向量都等于零。但若 $u=(1,-1)^{\mathsf T}$，由于 $D=I$，最佳常数等于零，误差平方为二。因而不存在有限 $C_Q$ 使
$$
 2\le C_Q\,u^{\mathsf T}L_Q u=0.
$$
块内边诱导图不连通，这正是不满足定理20.1 假设的地方。全图矩阵 $A=I$，来自每点的接地项，仍是严格正定的；只使用块内边来估计误差的局部方法失效，并不意味着整个问题不可解。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

**20.5 解。** 加权平均为 $(1\cdot0+3\cdot4)/(1+3)=3$，普通平均为二。相应 $D$ 范数平方误差分别为
$$
 1(0-3)^2+3(4-3)^2=12,
 \qquad
 1(0-2)^2+3(4-2)^2=16.
$$
由加权配平方恒等式 $\sum_i d_i(u_i-s)^2=\sum_i d_i(u_i-\bar u_Q)^2+d_Q(s-\bar u_Q)^2$，唯一最佳常数为三，且实际最小误差等于十二。普通算术平均除非两权重相同或值相同，否则不一定适合这一范数。

</div>

## 第二十一章

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

**21.1 解。** 内部 Laplacian 与质量矩阵分别为
$$
 L_Q=3\begin{pmatrix}1&-1\\-1&1\end{pmatrix},\qquad
 D_Q=4I.
$$
两个广义特征值是零与 $6/4=3/2$，对应方向分别为 $(1,1)^{\mathsf T}$、$(1,-1)^{\mathsf T}$。零方向若按 $D_Q$ 规范化则为 $(1,1)^{\mathsf T}/\sqrt8$。阈值 $1/2$ 时只有零方向严格小于阈值，因此保留一条方向。非零局部广义谱为 $3/2$，这也说明仅保留常数时的实际局部逼近常数是 $2/3$，优于阈值给出的上界二。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

**21.2 解。** 当 $\varepsilon=1/10$，$D=(11/10)I_4$。给定的误差向量对 D 内积下的常数方向正交，故最佳粗常数为零，误差平方 $4(11/10)=22/5$。两个强边两端值相等，不产生内边能量；弱边两端差二，贡献 $4/10$；两个接地端各贡献 $1/10$，总能量为 $6/10=3/5$。所以任何全局加权逼近常数必须满足
$$
 K\ge(22/5)/(3/5)=22/3.
$$
这个下界来自一个具体向量，不是把较松路径上界当作真实逼近常数。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

**21.3 解。** 直接从式 (21.6) 代入弱边权 $\varepsilon=1/10$，广义谱四项为
$$
 0,\quad\frac{20}{11},\quad
 1-\frac{\sqrt{101}}{11},\quad
 1+\frac{\sqrt{101}}{11}.
$$
由于 $11/2<\sqrt{101}<11$，第三项严格介于零和 $1/2$ 之间，而第二、第四项均大于一。故阈值 $1/2$ 保留零方向和反对称的低谱方向 $1-\sqrt{101}/11$，另外两个方向不保留。粗空间维数为二。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

**21.4 解。** 当 $\theta=1/2$，(21.3) 给
$$
 \|E_\theta\|_A\le1-\theta/2=3/4.
$$
预条件算子 $B_\theta A$ 的正谱在 $[\theta/2,1]=[1/4,1]$，故其谱条件数最多为四。三个保证数均只依赖阈值，而不依赖于弱边权的具体正值或对比度。但是建立这些保证所需的局部谱粗空间是从当前权重矩阵选出的，不能因此推断给定常数粗空间也有同样界。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

**21.5 解。** 局部能量是各内部边权乘值差平方之和，所以其零空间恰为每个连通分量上独立取常数的向量。三个分量可以分别取独立的常数，有三维零空间。在 $D_Q>0$ 的广义特征问题中，零特征空间与 $\ker L_Q$ 相同，因此任何正阈值都保留全部三个零方向，粗空间在该块的维数至少为三。若阈值从 $\theta_1$ 增至 $\theta_2$，且 $0<\theta_1\le\theta_2\le1$，原先所有小于 $\theta_1$ 的方向仍小于 $\theta_2$，故粗空间维数不减。收缩上界 $1-\theta/2$ 随阈值增大而变小，理论证书改善；这可能增加一次粗求解的代价，不能只据收缩界判断总运行时间。

</div>

## 第二十二章

[回到本章习题](22_smoothed_aggregation_locality_and_approximation.md#习题)

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

$D=2I$，$p(H)=I-A/4$，故 $P_p=(1/2,1/4)^{\mathsf T}$。原基列能量为 $2$，新基列能量为 $2(1/2)^2+2(1/4)^2-2(1/2)(1/4)=3/8$。这里算的是能量平方范数，并非用同样比例估计对任意细向量的粗逼近误差。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

取紧谱窗 $[0,1]$ 时，$\sigma_p=1$（在零取到）。但实际谱只有 $1$，$p(1)=0$，所以 $p(H)=0$，把单列消掉后秩为零。一个保持满列秩的充分条件是 $p$ 在 $H$ 的实际谱上处处非零；若没有这个充分条件，必须直接核对 $p(H)$ 在原粗空间上是否单射。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

在 $0<t\le\Lambda$，比值为 $\omega\sqrt{t}(2-\omega t)$。其导数为 $\omega(2-3\omega t)/(2\sqrt t)$，故若 $\Lambda\le2/(3\omega)$，最大值是 $\omega\sqrt\Lambda(2-\omega\Lambda)$；若 $\Lambda\ge2/(3\omega)$，最大值是 $(4/3)\sqrt{2\omega/3}$。临界情形两式相同。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

用 $I-A/4$ 作用到 $(0,0,1,1,0,0)^{\mathsf T}$，得 $(0,1/4,3/4,3/4,1/4,0)^{\mathsf T}$。支持只新增了第 2、5 点，正是块的外侧一层。原列跨块只有两条单位跳跃，能量为 $2$；新列从左到右的非零边差大小是 $1/4,1/2,1/2,1/4$，能量为 $2/16+2/4=5/8$。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

$P_0\mathbf1=\mathbf1$，且 $L\mathbf1=0$，所以 $H\mathbf1=0$。因此 $P_p\mathbf1=p(H)\mathbf1=p(0)\mathbf1$；$p(0)=1$ 时仍恰好再现常向量。即使每行的和保持为一，也不自动保证每个粗基函数的取值非负。

</div>

## 第二十三章

[回到本章习题](23_signed_galerkin_coarse_edges_and_preconditioning.md#习题)

<div data-mb-solution="ch23-ex01-answer" data-mb-for="ch23-ex01">

展开 $L=2I-T-T^{-1}$ 得
$$
 L^2=6I-4(T+T^{-1})+(T^2+T^{-2}),\qquad
 L^3=20I-15(T+T^{-1})+6(T^2+T^{-2})-(T^3+T^{-3}).
$$
八点环上这些距离在对应项没有重合。由 $SLS=L-\omega L^2+(\omega^2/4)L^3$，距离二的项为 $-\omega+3\omega^2/2$，距离三的项为 $-\omega^2/4$。

</div>

<div data-mb-solution="ch23-ex02-answer" data-mb-for="ch23-ex02">

$-1+4\omega-15\omega^2/4=-(15/4)(\omega-2/5)(\omega-2/3)$。故在题设范围内，恰有 $2/5<\omega<1/2$ 时为正。对任何粗向量，$x^{\mathsf T}A_cx=(SP_0x)^{\mathsf T}L(SP_0x)\ge0$。保留常值且不失秩时，只有常值方向能取零。单项正号并不妨碍整个二次型半正定。

</div>

<div data-mb-solution="ch23-ex03-answer" data-mb-for="ch23-ex03">

令 $a=x_1-x_2$、$b=x_2-x_3$。只要 $x$ 不是常值，减项与保留项的比为 $\beta(a+b)^2/(a^2+b^2)\le2\beta$，在 $a=b\ne0$ 达到等号，且这个方向可取成零均值。因此 $\theta=2\beta$。答案是 $0\le\beta<1/2$；等于 $1/2$ 时有非常值零模，再大时同一方向的能量变为负。

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

在零均值超平面上，$L_+=wbb^{\mathsf T}$，$b=e_i-e_j$。归一矩阵为 $w(L_-^{-1/2}b)(L_-^{-1/2}b)^{\mathsf T}$，唯一可能非零的特征值是 $wR$，故 (23.4) 取等。取非零零均值向量 $x=L_-^{-1}b$；当 $wR=1$ 时，$(L_--L_+)x=b-wb(b^{\mathsf T}x)=0$。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

在单位权三点路径上 $L_-f=f$；端点间减项给 $L_+f=2\beta f$。故 $x=f/(1-2\beta)$ 而 $y=f$，两者均为零均值且在各自方程中唯一。用 $L_-$ 近似逆作用以加速解原方程时，可以保留 $A_c$ 的残差并用 (23.3) 估计谱；若直接以 $y$ 为答案，便漏掉了 $(1-2\beta)^{-1}$ 的放大。

</div>


## 第二十四章

<div data-mb-solution="ch24-ex01-answer" data-mb-for="ch24-ex01">

$I-K=\begin{pmatrix}1-a&-b\\-b&1-c\end{pmatrix}$，由二阶对称矩阵的 Sylvester 判据，正定等价于 $1-a>0$ 且 $(1-a)(1-c)-b^2>0$。两个单独的对角条件只说明每条边单独的正性，不能保证行列式正。比如 $a=c=4/5,b=2/5$，则 $K$ 的特征值为 $6/5,2/5$，故非负，但 $I-K$ 有一个负特征值。

</div>

<div data-mb-solution="ch24-ex02-answer" data-mb-for="ch24-ex02">

由定理24.1与 (24.5)，行列式比为 $(1-3\beta)(1-\beta)$。$H$ 维数三，$S$ 的谱为 $3\beta,\beta,0$（$\beta>0$）。当 $\beta=1/4$ 时三个 $1-\sigma$ 都正，故正、负、零惯性分别为 $(3,0,0)$；当 $\beta=1/3$ 时为 $(2,0,1)$；当 $\beta=2/5$ 时为 $(2,1,0)$。这些结论均只在 $H$ 上计数，不额外计算原图的常数核。

</div>

<div data-mb-solution="ch24-ex03-answer" data-mb-for="ch24-ex03">

$K=a\begin{pmatrix}1&1\\1&1\end{pmatrix}$，特征值为 $2a,0$。因此正定条件为 $2a<1$。重复列产生的零特征值在 $I-K$ 中是单位特征值，不能产生 $A$ 的新零模；只有当 $2a=1$ 时才新增一个临界零方向。列依赖只说明实际减项秩小于列数。

</div>

<div data-mb-solution="ch24-ex04-answer" data-mb-for="ch24-ex04">

对 $f=b$，正图逆能量为 $k$；小矩阵为一阶 $K=k$，且 $z=b^\mathsf TL_-^{-1}b=k$。由 (24.7)，真实逆能量等于 $k+k^2/(1-k)=k/(1-k)$。当 $k\to1^-$ 且 $k>0$ 时，真实值与正图值之比 $1/(1-k)$ 发散，说明虽然正图预条件保持正性，接近临界时仍可能明显低估逆能量。

</div>

<div data-mb-solution="ch24-ex05-answer" data-mb-for="ch24-ex05">

由 (24.8)，$\delta\le 2\cdot0.005/0.2=0.05$。故 $\lambda_{\max}(K)\le0.92+0.05=0.97<1$，足以证明正定。归一矩阵就是 $I-S$，而 $S$ 的最大特征值与 $K$ 相同，所以其最小特征值至少为 $1-0.97=0.03$。

</div>

## 第二十五章

<div data-mb-solution="ch25-ex01-answer" data-mb-for="ch25-ex01">

由 (25.3)，$G_1=L_-^{-1}+L_-^{-1}BB^\mathsf TL_-^{-1}$。第二项半正定，所以 $G_0=L_-^{-1}\preceq G_1$；由定理25.1，$G_1\preceq A^{-1}$。也可在 $S$ 的特征基中验证 $1+\sigma\le1/(1-\sigma)$ 对 $0\le\sigma<1$ 成立。

</div>

<div data-mb-solution="ch25-ex02-answer" data-mb-for="ch25-ex02">

根据命题25.2，一次修正因子至多 $\theta^{k+1}\le(1/2)^{k+1}$。要求后者不超过 $1/16=(1/2)^4$，即 $k+1\ge4$，所以判据给最小 $k=3$。若实际 $\theta$ 比 $1/2$ 小，可能更短也足够，但这里只使用已认证上界。

</div>

<div data-mb-solution="ch25-ex03-answer" data-mb-for="ch25-ex03">

$1-\theta^2\ge1-(3/4)^2=7/16$。故 (25.4) 给 $\|e\|_A^2\in[7,7/(7/16)]=[7,16]$，开平方得到 $\|e\|_A\in[\sqrt7,4]$。这是精确误差的区间包围，不只是某个归一残差的数值。

</div>

<div data-mb-solution="ch25-ex04-answer" data-mb-for="ch25-ex04">

$S$ 全部特征值为 $24/25,8/25,0$。未补偿时 $1-\sigma^2$ 给三谱 $(49/625,561/625,1)$，条件数 $625/49$。补偿最大谱方向后该特征值改为一，得到 $(1,561/625,1)$，条件数 $625/561$。不能把原来的 $49/625$ 方向仍计作补偿后的最小特征值。

</div>

<div data-mb-solution="ch25-ex05-answer" data-mb-for="ch25-ex05">

全部正特征值方向均已选中，定理25.3的剩余最大谱值为零，(25.7) 两侧便完全相等，所以 $G_{k,\mathcal J}=A^{-1}$。$k=0$ 时 (25.8) 给
$$
 G_{0,\mathcal J}=L_-^{-1}
       +L_-^{-1}B
          \left(\sum_{\sigma_i>0}\frac{v_iv_i^\mathsf T}{1-\sigma_i}\right)
                        B^\mathsf TL_-^{-1}.
$$
若 $\sigma_i=0$，则 $Bv_i=L_-^{1/2}Uv_i=0$，故可把零特征值方向的 $v_iv_i^\mathsf T$ 加进中间和而不改变整体。于是中间和成为 $(I-K)^{-1}$，正是 (24.6)。

</div>


## 第二十六章

<div data-mb-solution="ch26-ex01-answer" data-mb-for="ch26-ex01">

$U=e_1,Z=e_2$，故 $C=0,\gamma=0$。误差取 $e=e_2$ 时右端 $Z^\mathsf T Ae=1$，粗系统 $0a=1$ 无解。取 $e=e_1$ 时右端为零，方程 $0a=0$ 的每个标量 $a$ 都是解，故粗校正不唯一。

</div>

<div data-mb-solution="ch26-ex02-answer" data-mb-for="ch26-ex02">

$\cos(\pi/3)=1/2,\tan(\pi/3)=\sqrt3$，故 $Q=\begin{pmatrix}1&\sqrt3\\0&0\end{pmatrix}$，两投影范数均为二。取 $e=e_2$，正交剩余 $e_2$ 范数一；斜剩余 $(-\sqrt3,1)^\mathsf T$ 范数二，达到 (26.6) 等号。

</div>

<div data-mb-solution="ch26-ex03-answer" data-mb-for="ch26-ex03">

$\|e_1\|_A=2$、$\|(1,2)^\mathsf T\|_A=\sqrt8=2\sqrt2$，故取 $U=e_1/2,\ Z=(1,2)^\mathsf T/(2\sqrt2)$。交叉 $C=Z^\mathsf T AU=1/\sqrt2$，所以 $\gamma=1/\sqrt2$。代入 (26.4)，得
$$
 Q=\begin{pmatrix}1&1/2\\0&0\end{pmatrix}.
$$
此算子的 Euclidean 范数不同于能量范数；作坐标变换 $A^{1/2}QA^{-1/2}$ 后即为 $\begin{pmatrix}1&1\\0&0\end{pmatrix}$，验证能量范数 $\sqrt2$。

</div>

<div data-mb-solution="ch26-ex04-answer" data-mb-for="ch26-ex04">

$\operatorname{ran}Q=\operatorname{span}(e_1)$，故 $P=\operatorname{diag}(1,0)$；$(I-P)e=(0,4)^\mathsf T$，$Q(I-P)e=(8,0)^\mathsf T$。于是 $(I-Q)e=(-8,4)^\mathsf T$，范数平方为八十，等于 $16+64$。正交剩余和附加斜分量确实正交。

</div>

<div data-mb-solution="ch26-ex05-answer" data-mb-for="ch26-ex05">

$\gamma=1/10$；由 (26.5) 投影范数为十。$C^{-1}\delta=(0,1/10)^\mathsf T$，而 $U$ 将系数等距映入能量空间，故粗校正误差范数为 $1/10$，达到 $\|\delta\|/\gamma=1/10$ 的上界。

</div>

## 第二十七章

<div data-mb-solution="ch27-ex01-answer" data-mb-for="ch27-ex01">

$\|E\|_A\le(1/2)/(2/3)=3/4<1$。于是该对称过程的误差因子至多 $9/16$，谱条件数上界为 $1/(1-9/16)=16/7$。

</div>

<div data-mb-solution="ch27-ex02-answer" data-mb-for="ch27-ex02">

由 (27.10) 前的矩阵式，
$$
 E=\begin{pmatrix}0&-1/2\\0&1/4\end{pmatrix},\quad
 E^\mathsf TE=\operatorname{diag}(0,5/16).
$$
因此 $\|E\|_2=\sqrt5/4<1$。$BA=I-E^\mathsf TE$ 的特征值为一和 $11/16$，条件数为 $16/11$，确实取到 (27.9) 的值。$s_1$ 不进入结果。

</div>

<div data-mb-solution="ch27-ex03-answer" data-mb-for="ch27-ex03">

$(I-\omega Q)e_2=(-1/2,1)^\mathsf T$，因此输出范数为 $\sqrt{1+1/4}=\sqrt5/2>1$。阻尼虽为正且小于一，仍然不能使孤立的斜粗步骤在所有方向非扩张。

</div>

<div data-mb-solution="ch27-ex04-answer" data-mb-for="ch27-ex04">

$\|E\|_2^2=(1+2^2)(1/2)^2=5/4>1$。对 $A=I$，$B=I-E^\mathsf TE=\operatorname{diag}(1,-1/4)$，有负特征值，因此非正定。这说明定理27.3的收缩前提不可去掉。

</div>

<div data-mb-solution="ch27-ex05-answer" data-mb-for="ch27-ex05">

$F=\operatorname{diag}(0,0.2,0.85)$，而 $T$ 仅在第 $(1,2)$ 处为 $0.6$。分开估计平方和 $0.85^2+0.6^2=1.0825>1$，无法认证。但是 $E^\mathsf TE=\operatorname{diag}(0,0.4,0.7225)$，所以 $\|E\|_2^2=0.7225<1$。同时 $H=\operatorname{diag}(1,0.96,0.2775)$，$\|TH^{-1/2}\|_2^2=0.36/0.96=3/8<1$，精确判据成功。失败的粗界将分别实现最大值的不同误差方向叠加起来，实际并无这个方向。

</div>


## 第二十八章

<div data-mb-solution="ch28-ex01-answer" data-mb-for="ch28-ex01">

$Q_1=\operatorname{diag}(1,0),Q_2=\operatorname{diag}(0,1)$，故
$S=\operatorname{diag}(1/4,3/4)$，$\mu=1/4$，由 (28.4) 得 $b_1=1-\mu=3/4$。水平方向向量属于 $S$ 最小特征空间，故达到最坏比例；直接看，只有概率 $1/4$ 抽到水平线才把该误差消除。

</div>

<div data-mb-solution="ch28-ex02-answer" data-mb-for="ch28-ex02">

两个松弛系数均给 $\omega(2-\omega)=3/4$。于是
$$
 b_{1/2}=b_{3/2}=1-(3/4)(1/4)=13/16,
 \qquad b_1=3/4=12/16.
$$
较小或较大的系数都使最坏一步平均能量比例增加 $1/16$，完全修正 $\omega=1$ 较优。

</div>

<div data-mb-solution="ch28-ex03-answer" data-mb-for="ch28-ex03">

水平分量在前 $k$ 次从未抽到水平空间时仍为二，概率 $(3/4)^k$；垂直分量在前 $k$ 次从未抽到垂直空间时仍为一，概率 $(1/4)^k$。故
$$
 \mathbb E e_k=(2(3/4)^k,(1/4)^k)^{\mathsf T},
 \qquad
 \mathbb E\|e_k\|^2=4(3/4)^k+(1/4)^k.
$$
每个分量只有原值或零，平方能量分量相加，不需要声称两事件独立；对于 $k\ge1$ 它们实际上互斥。

</div>

<div data-mb-solution="ch28-ex04-answer" data-mb-for="ch28-ex04">

$S=\operatorname{diag}(p_1+p_3,p_2)$，故 $\mu=\min(p_1+p_3,p_2)\le1/2$，因为两数相加一。等号的充要条件为 $p_2=1/2,p_1+p_3=1/2$，因此所有最优严格正概率为 $(t,1/2,1/2-t)$，$0<t<1/2$。三空间均匀抽样给 $\mu=1/3$，水平重复空间被过度分配，故不是最优。几何方向与选择编号并不等价。

</div>

<div data-mb-solution="ch28-ex05-answer" data-mb-for="ch28-ex05">

由 (28.5)，$\mathbb E\|e_k\|_A^2\le9(4/5)^k$，所以 Markov 不等式给
$$
 \mathbb P(\|e_k\|_A^2>1)\le\min(1,9(4/5)^k).
$$
要使上界至多 $1/10$，需 $(4/5)^k\le1/90$，即 $k\ge\log90/\log(5/4)$。该比值约为 $20.17$，故取整数 $k=21$ 足够，且这是该几何证书给出的最小整数步数。

</div>

## 第二十九章

<div data-mb-solution="ch29-ex01-answer" data-mb-for="ch29-ex01">

此时 $c=0$，故 $T=\operatorname{diag}(1/3,2/3)$，由 (29.6) 得 $\rho=2/3$。$S$ 的特征值为 $1/3,2/3$，从而 $b=1-\mu=2/3$。两个因子相等，因正交方向不会在不同投影间产生新方向。

</div>

<div data-mb-solution="ch29-ex02-answer" data-mb-for="ch29-ex02">

代入公式，
$$
 \rho=(1+1/4)/2=5/8,\qquad
 b=(1+1/2)/2=3/4,\qquad b^2=9/16.
$$
因 $9/16<10/16<12/16$，三个数满足 $b^2<\rho<b$。它们分别为最坏平均误差的平方指数、最坏平均能量的长期指数和重复使用锐一步最坏界的指数。

</div>

<div data-mb-solution="ch29-ex03-answer" data-mb-for="ch29-ex03">

记 $d_i=u_i^{\mathsf T}y_0$。由 (29.1)，
$$
 X_1=p d_1^2R_1+(1-p)d_2^2R_2.
$$
再乘一次二维传递矩阵，
$$
 \begin{aligned}
 X_2={}&[p^2d_1^2+p(1-p)c^2d_2^2]R_1\\
 &+[p(1-p)c^2d_1^2+(1-p)^2d_2^2]R_2 .
 \end{aligned}
$$
因 $\operatorname{tr}R_i=1$，取迹得
$$
 \mathbb E\|y_2\|^2
 =[p^2+p(1-p)c^2]d_1^2+
 [(1-p)^2+p(1-p)c^2]d_2^2.
$$
这保留初始方向在两个余空间投影的分量，并不只使用初始单位能量。

</div>

<div data-mb-solution="ch29-ex04-answer" data-mb-for="ch29-ex04">

记 $E_{ij}=e_i e_j^{\mathsf T}$。第 $i$ 个修正的余投影 $R_i$ 为将第 $i$ 坐标置零而保持其它坐标的对角矩阵。于是 $R_iE_{jj}R_i$ 在 $i=j$ 时为零，否则恒为 $E_{jj}$，故 $M(E_{jj})=(1-p_j)E_{jj}$。对 $j\ne k$，$R_i(E_{jk}+E_{kj})R_i$ 在 $i\in\{j,k\}$ 时为零，否则保持，故这类基的特征值为 $1-p_j-p_k$。最大值因此为 $\rho=1-\min_i p_i$，正好等于 $b$。又 $M^k(I)=\sum_j(1-p_j)^kE_{jj}$，所以 $b_k=b^k$ 对每个整数步数成立，此时重复一步最坏界确实锐。

</div>

<div data-mb-solution="ch29-ex05-answer" data-mb-for="ch29-ex05">

用 $R_1R_2R_1=c^2R_1$ 及对称式，
$$
 M(R_1+R_2)=\tfrac12(1+c^2)(R_1+R_2)
 =\rho(R_1+R_2).
$$
而 $M(I)=\tfrac12(R_1+R_2)$，故对 $k\ge1$，
$$
 M^k(I)=\tfrac12\rho^{k-1}(R_1+R_2).
$$
两个余投影与原校正投影一样具有夹角 $\theta$，其和的特征值为 $1+c$、$1-c$（也由迹二及行列式 $1-c^2$ 可直接核对）。由 (29.3)，
$$
 b_k=\frac{1+c}{2}\rho^{k-1}=b\rho^{k-1}.
$$
这给每步最坏平均平方能量的精确值，不仅是渐近指数。

</div>


## 第三十章

<div data-mb-solution="ch30-ex01-answer" data-mb-for="ch30-ex01">

正交坐标投影之和恰为 $I$，故 $\lambda=1$。取 $\vartheta=1$，(30.5) 因子为 $1-1/m$。实际上选取最大非零坐标并把它投影消去时，其余坐标保持，已消去的坐标不再产生。只要还有非零坐标，完全贪心便选择某个非零者，所以至多 $m$ 个此类操作全部归零。统一一步因子没有利用已清空坐标越来越多这一额外结构，因此可较保守。

</div>

<div data-mb-solution="ch30-ex02-answer" data-mb-for="ch30-ex02">

两投影矩阵分别为 $\begin{pmatrix}1&0\\0&0\end{pmatrix}$ 和 $\tfrac12\begin{pmatrix}1&1\\1&1\end{pmatrix}$，其和为 $\begin{pmatrix}3/2&1/2\\1/2&1/2\end{pmatrix}$。迹为二，行列式为 $1/2$，特征值为 $1\pm1/\sqrt2$，最小值 $\lambda=1-1/\sqrt2>0$。由 (30.5) 对 $m=2,\vartheta=1$ 得平方因子上界 $1-\lambda/2=(1+1/\sqrt2)/2$。

</div>

<div data-mb-solution="ch30-ex03-answer" data-mb-for="ch30-ex03">

第一次访问标签一、二、三的时刻依次为 $1,3,5$，和为九。第一种 (30.7) 因子为 $1-1/9=8/9$；保守的 $mL=15$ 给 $1-1/15=14/15$。二者都有效，利用实际第一次访问时刻给出的界更紧。

</div>

<div data-mb-solution="ch30-ex04-answer" data-mb-for="ch30-ex04">

统一窗口因子 $q=1-\lambda/(mL)=1-(1/2)/6=11/12$。第十一步之前有 $\lfloor11/3\rfloor=3$ 个完整窗口，剩余两步不会增加能量，故
$\|e_{11}\|_A^2\le(11/12)^3\|e_0\|_A^2$。
这是平方能量界；范数界需要对该因子开平方。

</div>

<div data-mb-solution="ch30-ex05-answer" data-mb-for="ch30-ex05">

在 $\mathbb R^2$ 取 $e_0=(0,1)^{\mathsf T}$，它与第一个坐标空间正交。若始终访问第一个空间，则每次 $Q_1e=0$，所以 $e_k=e_0$，能量恒为一。若额外访问第二个空间，$Q_2e_0=e_0$，故正交补校正立即使误差变零，能量从一降为零。例子说明空间总共张成并不自动意味着每个实际访问序列有效。

</div>

## 第三十一章

<div data-mb-solution="ch31-ex01-answer" data-mb-for="ch31-ex01">

代入 $\delta=1/5,\lambda=1/2,mL=12$，得 $\rho=1-(1/5)(1/2)/12=119/120$。第十步之前有 $\lfloor10/4\rfloor=2$ 个完整窗口，故
$\mathbb E\|e_{10}\|_A^2\le(119/120)^2\|e_0\|_A^2$。
剩余两步由逐点能量不增处理，不需要任何独立抽样假设。

</div>

<div data-mb-solution="ch31-ex02-answer" data-mb-for="ch31-ex02">

对于转移矩阵 $\begin{pmatrix}0&1\\1&0\end{pmatrix}$，任意连续两步必访问两个标签，覆盖条件的概率是严格的一。虽存在周期二，有限路径覆盖仍然成立，正对应命题31.2不假定非周期性的原因。首次校正后误差位于最后标签正交补线上；每一步都切换到另一线，平方范数每次精确乘 $c^2$，所以 $\|e_k\|^2=c^{2(k-1)}\|e_1\|^2$ 对 $k\ge1$ 成立。

</div>

<div data-mb-solution="ch31-ex03-answer" data-mb-for="ch31-ex03">

均方因子为 $1-1/3+(1/3)(1/4)=3/4$。典型路径因子为 $c^{2\beta}=(1/2)^{2/3}$。其立方为 $1/4$，而 $(3/4)^3=27/64>1/4$，故典型因子严格较小。即单条典型路径的能量衰减更快，而包含较少切换的少数实现抬高了平均平方能量。

</div>

<div data-mb-solution="ch31-ex04-answer" data-mb-for="ch31-ex04">

此时 $c^2=1/4$，矩阵为
$$
 M=\begin{pmatrix}4/5&1/10\\1/20&3/5\end{pmatrix}.
$$
特征值的平均为 $7/10$，判别式根项为
$$
 \sqrt{[(4/5-3/5)/2]^2+(1/10)(1/20)}
        =\sqrt{1/100+1/200}=\frac{\sqrt6}{20}.
$$
所以最大特征值 $\rho_*=7/10+\sqrt6/20$。代 (31.9) 中 $(p-q)/2=-1/10$，$pq c^4=(2/25)(1/16)=1/200$，完全相同。

</div>

<div data-mb-solution="ch31-ex05-answer" data-mb-for="ch31-ex05">

若 $P_{ij}=p_j$ 对全部 $i$，则
$\sum_iP_{ij}X_i^{(k)}=p_j\sum_i X_i^{(k)}=p_j X^{(k)}$。由 (31.5) 得 $X_j^{(k+1)}=p_jR_j X^{(k)}R_j$，所以对 $j$ 求和，
$$
 X^{(k+1)}=\sum_jp_jR_jX^{(k)}R_j .
$$
这正是独立抽样模型的整体二阶矩算子；若各转移行不同，则该消去状态分块的步骤一般不成立。

</div>
