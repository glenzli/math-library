# 第一百章　经典 Hall 代数的 Hopf 余乘与显式原始元

Hall 乘法通过计数子模与商给出。反向看，一个模可以按其子模与商拆分为两份基元。若直接使用相同计数作为余乘系数，一般不会与乘法兼容；上一章的自同构群质量配对正好给出修正。本章从对称函数环的余乘出发，证明修正后的子模拆分确为 Hopf 余乘，并利用 socle 子空间的有限 Gaussian 乘积写出每个次数的显式原始元。

## 100.1 对称函数环的 Hopf 结构

沿用 $\Lambda_\mathbb Q=\mathbb Q[p_1,p_2,\ldots]$，定义余乘、余单位和对极
$$
 \Delta_\Lambda(p_r)=p_r\otimes1+1\otimes p_r,\qquad
 \varepsilon(p_r)=0,\qquad S(p_r)=-p_r.
 \tag{100.1}
$$
它们分别按代数同态延拓（交换环中反同态效果相同），且 $\varepsilon(1)=1$。余乘的结合性在每个生成元上化为三个位置之和
$p_r\otimes1\otimes1+1\otimes p_r\otimes1+1\otimes1\otimes p_r$；余单位恒等式显然。对极恒等式在 $p_r$ 上为 $-p_r+p_r=0$，对任意多项式，乘法复合 $(S\otimes1)\Delta$ 恰是把所有 $p_r$ 取成 $-p_r+p_r=0$ 的代数同态，故等于单位复合余单位；另一侧同理。这证明得到连通分次、交换且余交换的 Hopf 代数。

设 $t=q^{-1}$，由第99.5节，幂和基配对为
$$
 \langle p_\lambda,p_\mu\rangle_t
 =\delta_{\lambda,\mu}\prod_{r\ge1}c_r!\left(\frac r{1-t^r}\right)^{c_r},
$$
其中 $c_r$ 是 $\lambda$ 中部件 $r$ 的重数。在张量积上采用乘积配对。证明乘法与余乘伴随：
$$
 \langle fg,h\rangle_t=\langle f\otimes g,\Delta_\Lambda h\rangle_t .
 \tag{100.2}
$$
只需检查 $f,g,h$ 为幂和单项式。若 $h$ 的重数不等于 $f,g$ 重数之和，两侧为零。否则固定 $r$，假设两输入重数为 $a,b$，输出为 $a+b$。$\Delta_\Lambda$ 展开在该位置给二项系数 $\binom{a+b}a$，乘以两个输入各自范数的因子
$$
 a!\left(\frac r{1-t^r}\right)^a b!\left(\frac r{1-t^r}\right)^b
$$
恰为 $(a+b)!(r/(1-t^r))^{a+b}$，正是输出范数。对每个 $r$ 相乘即可得到 (100.2)。

## 100.2 Hall 余乘的精确质量因子

在 $\mathcal H_q\otimes\mathbb Q$ 上取第99.1节的未归一配对 $(u_\lambda,u_\mu)_q=\delta_{\lambda,\mu}/a_\lambda(q)$。设 $\Phi$ 为 (97.5) 的代数同构。通过 $\Phi$ 搬回 (100.1) 的余乘，定义
$$
 \Delta_{\mathcal H}=(\Phi^{-1}\otimes\Phi^{-1})\Delta_\Lambda\Phi.
$$
因 $\Phi$ 保持次数，而第99.1节的配对归一化在次数 $n$ 上恰乘 $q^n$，对于张量因素各自次数 $a,b$，缩放乘积为 $q^a q^b=q^{a+b}$。故 (100.2) 搬回后，对未归一配对仍有
$$
 (fg,h)_q=(f\otimes g,\Delta_\mathcal H h)_q .
$$
设 $\Delta_\mathcal H u_\lambda=\sum_{\mu,\nu}c_{\mu,\nu}^{\lambda}u_\mu\otimes u_\nu$，则
$$
 \frac{F_{\mu,\nu}^{\lambda}(q)}{a_\lambda(q)}
 =(u_\mu u_\nu,u_\lambda)_q
 =\frac{c_{\mu,\nu}^{\lambda}}{a_\mu(q)a_\nu(q)} .
$$
由此得到明确公式
$$
 \boxed{\Delta_\mathcal H u_\lambda
 =\sum_{\mu,\nu}\frac{a_\mu(q)a_\nu(q)}{a_\lambda(q)}
 F_{\mu,\nu}^{\lambda}(q)\,u_\mu\otimes u_\nu.}
 \tag{100.3}
$$
这是真正的 Hopf 余乘，因为它由已证明的 Hopf 结构经代数同构搬回，而非只证明了余结合性。特别地它与 Hall 乘法兼容。其系数一般为有理数，所以本节工作的对象为有理系数 Hall 代数，不断言原整数代数在这一余乘下闭合。

例如半单基元 $E_r=u_{(1^r)}$，子模与商也只能是半单。可直接代入 (96.6)、(98.2)，得到
$$
 \Delta_\mathcal H(E_r)=\sum_{a+b=r}q^{-ab}E_a\otimes E_b.
 \tag{100.4}
$$
计算中 $a_{(1^a)}=|\mathrm{GL}_a|$，乘上子空间数 $\displaystyle {r\brack b}_q=|\mathrm{GL}_r|/(q^{ab}|\mathrm{GL}_a||\mathrm{GL}_b|)$，分母约去，恰余 $q^{-ab}$。

## 100.3 集体生成函数与原始元

记 $A_n=\sum_{\lambda\vdash n}u_\lambda$（$A_0=1$）及第九十七章的 $U(z)=\sum_n A_nz^n$。由于 $\Phi(A_n)=h_n$，而 $h_n$ 满足 $\Delta h_n=\sum_{a+b=n}h_a\otimes h_b$（完全对称函数的变量并集生成式），故
$$
 \Delta_\mathcal H(A_n)=\sum_{a+b=n}A_a\otimes A_b.
 \tag{100.5}
$$
即在形式幂级数意义下 $\Delta U(z)=(U(z)\otimes1)(1\otimes U(z))$，称为群状生成式。

定义正次数原始元 $\pi_r=\Phi^{-1}(p_r)$。由 (100.1)，
$$
 \Delta_\mathcal H(\pi_r)=\pi_r\otimes1+1\otimes\pi_r .
$$
它们也通过对数确定：
$$
 \log U(z)=\sum_{r\ge1}\frac{\pi_r}{r}z^r
 \tag{100.6}
$$
因为在对称函数环中 $\log(\sum_nh_nz^n)=\sum_{r\ge1}p_rz^r/r$。这里 $\log$ 为有理系数形式级数，$U(0)=1$ 保证定义良好。

事实上每个正次数 $r$ 的原始元空间只有一维。若多项式 $f$ 在幂和生成元上原始，则 $f(P+P')=f(P)+f(P')$，其中 $P,P'$ 为两组独立幂和坐标。逐个对 $P'$ 的某坐标求偏导后令 $P'=0$，推出 $f$ 对该坐标的偏导恒为常数。由于特征为零，$f$ 必为线性多项式且常数项零；若又要求固定加权次数 $r$，则只能为 $p_r$ 的倍数。经 $\Phi$ 搬回即得结论。

## 100.4 原始元的 Jordan 型显式表达

令 $w$ 为辅助形式变量，定义 $E_w(z)=\sum_{k\ge0}(-w)^k q^{\binom k2}E_k z^k$。第97.4–97.5节的计算并不需要规定 $w$ 的具体值：在 $U(z)E_w(z)$ 中，$u_\lambda z^{|\lambda|}$ 的系数是
$$
 \sum_k(-w)^k q^{\binom k2}{\ell(\lambda)\brack k}_q
 =\prod_{j=0}^{\ell(\lambda)-1}(1-wq^j).
 \tag{100.7}
$$
这是因为求和遍历了全部半单子模，不再限制商的类型。经 $\Phi$ 后 $E_w(z)$ 变为 $\prod_i(1-w x_i z)$，而 $U(z)$ 变为 $\prod_i(1-x_i z)^{-1}$。故对 $w$ 求偏导并在 $w=1$ 处取负号，得到
$$
 -\left.\frac{\partial}{\partial w}
 \prod_i\frac{1-wx_i z}{1-x_i z}\right|_{w=1}
 =\sum_i\frac{x_i z}{1-x_i z}=\sum_{r\ge1}p_r z^r.
$$
每个次数只含有限项，可逐次操作。在原 Hall 代数中，对 (100.7) 求同一导数：非空分拆的 $j=0$ 因子是 $1-w$，在 $w=1$ 为零，导数只有落在这一因子时才可能非零。外部负号抵消因子的导数负号，空分拆的导数为零。于是得到整数系数的完整显式式子
$$
 \boxed{\pi_r=\sum_{\lambda\vdash r}
       \left(\prod_{j=1}^{\ell(\lambda)-1}(1-q^j)\right)u_\lambda.}
 \tag{100.8}
$$
例如 $\pi_1=u_{(1)}$、$\pi_2=u_{(2)}+(1-q)u_{(1,1)}$，而
$$
 \pi_3=u_{(3)}+(1-q)u_{(2,1)}
              +(1-q)(1-q^2)u_{(1,1,1)}.
$$
每个 $\pi_r$ 的循环模基元 $u_{(r)}$ 系数为一，因此它是有理原始子空间非零生成元，且整数格上的原始元素恰为 $\mathbb Z\pi_r$：一个有理倍数若有整数的全部系数，观察 $u_{(r)}$ 的系数已迫使有理倍数为整数。这里整数原始的含义是整数基组合在有理余乘下满足原始等式。

## 100.5 原始基的内积与对极

由 $\Phi(\pi_r)=p_r$ 及第99.1节的配对缩放，
$$
 (\pi_r,\pi_s)_q
 =\delta_{r,s}\frac{q^{-r}r}{1-q^{-r}}
 =\delta_{r,s}\frac r{q^r-1}.
 \tag{100.9}
$$
不同次数自动配对为零，而同次数原始空间一维。由于幂和自由生成对称函数环，$\pi_1,\pi_2,\ldots$ 是 Hall 有理代数的自由多项式生成元。对极在这些原始元上为 $-\pi_r$，所以在原始单项式 $\pi_\lambda=\prod_i\pi_{\lambda_i}$ 上作用为 $(-1)^{\ell(\lambda)}\pi_\lambda$。它通常不会把某个 Jordan 型基元只乘一个符号，因为基变换 (100.8) 及其乘积混合多个类型。

例如由 (100.3)，
$$
 \begin{aligned}
 \Delta u_{(2)}&=u_{(2)}\otimes1+1\otimes u_{(2)}
 +(1-q^{-1})u_{(1)}\otimes u_{(1)},\\
 \Delta u_{(1,1)}&=u_{(1,1)}\otimes1+1\otimes u_{(1,1)}
 +q^{-1}u_{(1)}\otimes u_{(1)}.
 \end{aligned}
$$
两式按 (100.8) 相加，交叉系数为 $1-q^{-1}+(1-q)q^{-1}=0$，从直接子模计数也核对了原始性。

## 习题

<div data-mb-exercise="ch100-ex01">

利用 $E_1,E_2$ 对应的 $\operatorname{GL}$ 群大小及 Hall 子空间数，直接计算 $\Delta_\mathcal H(E_2)$，据此核对余乘对 $\Phi(E_2)=q^{-1}e_2$ 的相容性。

</div>

<div data-mb-exercise="ch100-ex02">

用 (100.8) 写出 $\pi_4$ 的全部 Jordan 型系数，并解释为何它在整数基格中不能写为某个整数元素的非平凡整数倍。

</div>

<div data-mb-exercise="ch100-ex03">

用 $a_{(2)}(q),a_{(1,1)}(q)$ 和 (99.1)，直接计算 $(\pi_2,\pi_2)_q$，核对 (100.9)。

</div>

<div data-mb-exercise="ch100-ex04">

证明原始单项式 $\pi_1^2$ 不是原始元；计算其余乘并说明它为什么不违反每个次数原始子空间恰一维的结论。

</div>

<div data-mb-exercise="ch100-ex05">

利用 $u_{(1)}^2=u_{(2)}+(q+1)u_{(1,1)}$ 以及 (100.8) 中的 $\pi_2$，求对极 $S(u_{(2)})$ 和 $S(u_{(1,1)})$ 的 Jordan 基表达。

</div>
