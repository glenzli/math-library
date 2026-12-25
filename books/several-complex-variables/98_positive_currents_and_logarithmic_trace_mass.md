# 第九十八章　正流与对数奇点的迹质量

光滑形式可以逐点外积，然而带奇点的势通常只能在积分中解释它的二阶导数。把这样的导数当作对测试微分形式的线性作用，就可以使用流（current）的语言保存解析奇点的曲率信息。本章首先建立分布意义的闭正 $(1,1)$ 流与迹测度，再精确计算两种对数势的局部质量。线性迹质量和前面研究过的非线性 Monge–Ampère 质量有本质区别，两者的归一化和维数效应在这些例子中都可以直接看清。

## 98.1　从局部可积函数得到二阶流

设 $D\subset\mathbb C^n$ 为域，$u\in L^1_{\rm loc}(D)$ 为实函数。一个 $(1,1)$ 流是作用于光滑紧支撑 $(n-1,n-1)$ 测试形式的连续线性泛函（测试形式空间取通常的分布测试拓扑）。定义
$$
               \langle\mathcal D u,\eta\rangle
                 =\int_D u\,\mathcal D\eta,\qquad
               \mathcal D=\frac{i}{2\pi}\partial\bar\partial .
\tag{98.1}
$$
当 $u$ 光滑时，这正是 $\int_D\mathcal D u\wedge\eta$：对两次导数作分部积分，使用 $\partial\bar\partial=-\bar\partial\partial$，与第八十六章的积分恒等式同号。它延续了 (84.1) 中的归一化，但此处只定义了单个二阶导数，并没有把若干分布型流任意相乘。

流的 $\partial$、$\bar\partial$ 可通过测试形式的分部积分定义，保留微分形式的次数符号。因此由微分平方为零，$\mathcal D u$ 是闭流，亦即 $\partial(\mathcal D u)=\bar\partial(\mathcal D u)=0$。若 $u_k\to u$ 局部 $L^1$，则 (98.1) 中 $\mathcal D\eta$ 紧支撑、系数有界，故 $\mathcal D u_k\to\mathcal D u$ 于分布意义。

将 $(n-1,n-1)$ 正测试形式取为由非负光滑系数乘 $n-1$ 个形如 $i\alpha\wedge\bar\alpha$ 的因子相乘，再取有限和，其中 $\alpha$ 是 $(1,0)$ 形式。一个实 $(1,1)$ 流称为正，若它在这些紧支撑测试形式上取非负值。若 $u$ 局部可积且 psh，则 $\mathcal D u$ 是正流：使用第八十七章的非负卷积核，局部平滑势 $u_\epsilon$ 为光滑 psh（圆盘上的次平均不等式在非负核积分后保持）。这里的积分可先在稍大紧邻域选统一上界，再对负部用 Tonelli。标准卷积逼近给出局部 $L^1$ 收敛，因此正的光滑形式 $\mathcal D u_\epsilon$ 对任意这样的测试形式取极限后仍非负。这个论证只要求 $u\in L^1_{\rm loc}$ 与 psh，并不要求 $u$ 连续。

## 98.2　迹测度及其质量系数

记 $\beta=\mathcal D\|z\|^2$。对非负测试函数 $\chi\in C_c^\infty(D)$，正流的作用 $\langle\mathcal D u,\chi\beta^{n-1}\rangle\ge0$。因此将其记为测度
$$
                       \mu_u=\mathcal D u\wedge\beta^{n-1}.
\tag{98.2}
$$
具体地，任取紧集 $K\Subset D$，选非负紧支撑截断 $\chi_0=1$ 于 $K$ 的邻域。对实光滑测试函数 $\chi$ 支撑于 $K$，正性给
$$
          |\langle\mathcal D u,\chi\beta^{n-1}\rangle|
              \le\|\chi\|_\infty\langle\mathcal D u,\chi_0\beta^{n-1}\rangle.
$$
故它是局部零阶正泛函，可用光滑一致逼近扩张为连续紧支撑函数上的正泛函；Riesz 表示得唯一局部有限非负 Radon 测度。这就是迹测度，而不是 $\mathrm{MA}(u)$。

光滑时在一点酉对角化 $H_u=(u_{z_j\bar z_k})$，$\beta$ 在每个标准方向的系数为 $dx_j\wedge dy_j/\pi$。外积直接计算给
$$
               \mu_u=\frac{(n-1)!}{\pi^n}\operatorname{tr}(H_u)\,dV
                   =\frac{(n-1)!}{4\pi^n}\Delta_{\mathbb R^{2n}}u\,dV.
\tag{98.3}
$$
这是线性的。不同于复 Monge–Ampère 行列式，除非 $H_u$ 本身为零，否则一个非零正半定 Hessian 的迹不会因为秩不满而消失。

若 $u_k,u$ 均局部可积 psh，且 $u_k\to u$ 局部 $L^1$，由分布收敛，$\mu_{u_k}$ 对光滑测试函数收敛到 $\mu_u$。又通过取等于 $1$ 于给定紧集的固定截断，正性使 $\mu_{u_k}$ 在该紧集上的质量一致有界。因此与第八十七章的论证一样，可扩张到所有紧支撑连续测试函数的弱收敛。

## 98.3　径向对数与超平面对数的迹质量

对径向光滑势 $u(z)=f(t)$、$t=\|z\|^2$，85.1 节的特征值公式给 $\operatorname{tr}H_u=n f'(t)+tf''(t)$。再用 (98.3) 和极坐标积分，得到
$$
        \int_{B(0,R)}\mu_u
             =\int_0^{R^2}t^{n-1}(nf'(t)+tf''(t))\,dt
             =R^{2n}f'(R^2).
\tag{98.4}
$$
取 $u_\epsilon=\log(t+\epsilon)$。这些势随 $\epsilon\downarrow0$ 下降到 $u=\log\|z\|^2$。对紧球内，$\log(t+\epsilon)$ 有统一上界，且 $|\log t|$ 可积（靠近零积分 $\int_0^Rr^{2n-1}|\log r|\,dr$ 有限）；因此局部 $L^1$ 收敛。由 (98.4)，$\mu_{u_\epsilon}(B(0,R))=R^{2n}/(R^2+\epsilon)$，且迹测度弱收敛到 $\mu_u$。对固定 $R>0$，利用开球及稍小闭球的弱极限不等式和半径 $R'\uparrow R$，再以稍大球的界封住，可得
$$
                     \mu_u(B(0,R))=R^{2n-2}.
\tag{98.5}
$$
具体来说，对于 $r<R$，有 $\mu_u(B_R)\ge\mu_u(\overline B_r)\ge\limsup_\epsilon\mu_{u_\epsilon}(\overline B_r)=r^{2n-2}$；另一方面 $\mu_u(B_R)\le\liminf_\epsilon\mu_{u_\epsilon}(B_R)=R^{2n-2}$。令 $r\uparrow R$ 即得等式（$n=1$ 时读为 $1$）。所以在 $n\ge2$ 时该迹测度在原点没有原子；而在 $n=1$ 时，结合原点外迹密度为零，它是 Dirac 测度。

另一种势 $v=\log|z_1|^2$ 满足 $\mathcal D v=[z_1=0]$（第六十三章的一元 Poincaré–Lelong 计算与其余变量的 Fubini 积分），其迹测度在超平面上的限制等于 $\beta^{n-1}$。因此 $\mu_v(B(0,R))=R^{2n-2}$，恰与 (98.5) 相同。但 $n\ge2$ 时前者质量分布在超平面上，后者在原点外具有正的光滑密度。两者的归一化局部迹质量 $\mu(B(0,R))/R^{2n-2}$ 都恒等于 $1$，是通常 Lelong 数的这两个基本对数模型；本章尚未证明一般闭正流的该比值必有极限。

## 习题

<div data-mb-exercise="ch98-ex01">

**练习 98.1。** 若 $u(z)=\sum_j a_j|z_j|^2$、$a_j\ge0$，分别计算 $\mu_u$ 和 $\mathrm{MA}(u)$ 的密度，并说明在 $n\ge2$、恰一个 $a_j>0$ 时其区别。

</div>

<div data-mb-exercise="ch98-ex02">

**练习 98.2。** 对 $u=\|z\|^{2m}$（整数 $m\ge1$），利用 (98.4) 计算球内迹质量及 $\mu_u(B(0,R))/R^{2n-2}$，然后令 $R\downarrow0$。

</div>

<div data-mb-exercise="ch98-ex03">

**练习 98.3。** 在 $n\ge2$ 的情形，对 $u=\log\|z\|^2$ 在原点外的光滑迹密度积分，验证它已给出 (98.5) 的全部质量，因而原点处不存在额外的 Dirac 质量。

</div>

<div data-mb-exercise="ch98-ex04">

**练习 98.4。** 取 $u=a\log|z_1|^2+b\log|z_2|^2$ 于 $\mathbb C^n$，$n\ge2$、$a,b\ge0$。求 $\mathcal D u$ 和归一化迹质量的径向比值。

</div>

<div data-mb-exercise="ch98-ex05">

**练习 98.5。** 对 $u=\log\|z\|^2$ 和 $v=\log|z_1|^2$，比较两者局部迹质量的比值以及负指数权的可积性阈值，说明前者不能单独决定后者（设 $n\ge2$）。

</div>

[本章习题解答](SOLUTIONS.md#第九十八章)
