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
