# 第九十七章 Sigma 加法公式、Theta 互证与准模 E₂ 常数

上一章构造了 ζ、σ 两个与 Weierstrass 椭圆函数相关的正规对象，并确定它们的准周期性质。现在将准周期完全相消，就能以 σ 的商构造新的双周期亚纯函数，进而由极点主部恢复椭圆函数的加法公式。另一方面，前面已经独立建立 Jacobi theta 的正规乘积与零点，本章证明 σ 与 theta 的比值只相差一个明确的二次指数，并从零点展开精确求出 ζ 的完整准周期和准模形式 E₂ 之间的常数。

## 97.1 σ 加法恒等式

固定 $v\notin\Lambda$，定义关于 $u$ 的亚纯函数
$$
F_v(u)=\frac{\sigma(u+v)\sigma(u-v)}{\sigma(u)^2\sigma(v)^2}.
$$
当 $u$ 平移一个基周期 $\omega_i$，分子乘两个负号及指数因子 $e^{\eta_i(u+v+\omega_i/2)}e^{\eta_i(u-v+\omega_i/2)}=e^{\eta_i(2u+\omega_i)}$；分母 $\sigma(u)^2$ 乘上完全相同的指数与符号。故 $F_v$ 双周期。又由 σ 奇性，$F_v(-u)=F_v(u)$，并且在 $u=0$，分子趋 $-\sigma(v)^2$、分母主项为 $u^2\sigma(v)^2$。因此主部仅 $-u^{-2}$（偶性消去 $u^{-1}$）。除格点外没有可能的极点，于是 $F_v(u)+\wp(u)$ 全纯双周期，为常数。取 $u=v$，分子有因子 $\sigma(0)=0$ 且分母非零，故常数恰 $\wp(v)$。证得
$$
\boxed{\wp(v)-\wp(u)=
\frac{\sigma(u+v)\sigma(u-v)}{\sigma(u)^2\sigma(v)^2}.}
$$
此恒等式在合法参数处成立，并延续为亚纯恒等式。令 $v\to u$ 且 $u\notin\Lambda$，左右除以 $v-u$，由 $\sigma'(0)=1$ 得
$$
\boxed{\wp'(u)=-\frac{\sigma(2u)}{\sigma(u)^4}.}
$$
因此半周期处 $\wp'$ 的零点，也可从 $\sigma(2u)$ 在格点的零点看到。对任意 $u,v$ 通过对数导数还可导出 ζ 加法律，但下一节给出直接极点证明以避免在可能零点处不合法地直接取对数。

## 97.2 ζ 加法律及半周期退化

当 $v,2v\notin\Lambda$，设
$$
A(u)=\zeta_\Lambda(u+v)-\zeta_\Lambda(u)-\zeta_\Lambda(v),\quad
B(u)=\frac12\frac{\wp'(u)-\wp'(v)}{\wp(u)-\wp(v)}.
$$
由于准周期常数相消，$A(u)$ 是双周期亚纯函数。在模格点的 $u=0,-v$ 处，它分别有简单极点主部 $-1/u,\ 1/(u+v)$，其余处全纯。$B$ 也是双周期。由第94章 $\wp$ 的两张原像分类，分母零点模格点是 $u=\pm v$，皆简单；在 $v$ 分子也零因而可去，在 $-v$ 以第95章的展开得商为 $2/(u+v)+O(u+v)$，故 $B$ 具有相同的简单极点主部。在 $u=0$ 附近，商为 $-2/u+O(u)$，也给相同主部。两者差无极点且双周期，必为常数。在 $u\to0$ 时，$A(u)=-1/u+O(u)$，$B(u)=-1/u+O(u)$，常数为零。因此
$$
\boxed{\zeta_\Lambda(u+v)=\zeta_\Lambda(u)+\zeta_\Lambda(v)
+\frac12\frac{\wp'(u)-\wp'(v)}{\wp(u)-\wp(v)}.}
$$
类似第95章的加法式，这条公式可按亚纯恒等延续到其他允许的参数。取 $v=\omega_i/2=h_i$，$\wp'(h_i)=0,\ \wp(h_i)=e_i,\ \zeta_\Lambda(h_i)=\eta_i/2$，得
$$
\zeta_\Lambda(u+h_i)-\zeta_\Lambda(u)-\eta_i/2
=\frac{\wp'(u)}{2(\wp(u)-e_i)}.
$$
这里半周期平移的 ζ 修正等于一个简单的对数导数；它与第95章 $\wp$ 半周期平移的有理式形成对应。

## 97.3 σ 的 theta 识别

记 $\tau=\omega_2/\omega_1\in\mathbb H$，$q=e^{i\pi\tau}$，采用 $q^{1/4}=e^{i\pi\tau/4}$ 及其他分数幂的同一指数规范。第78章的实 nome 三重积恒等式可延续到上半平面：级数与无穷乘积在 $\tau$ 的紧子集上局部一致收敛（$|q|$ 有严格小于一的共同上界），两方全纯且在正虚轴相等，由恒等定理一致。因此
$$
\theta_1(w|\tau)=2q^{1/4}\sin w
\prod_{n\ge1}(1-q^{2n})(1-q^{2n}e^{2iw})(1-q^{2n}e^{-2iw})
$$
的所有零点恰是 $\pi(\mathbb Z+\tau\mathbb Z)$，均简单：在该格的纯实整数线上只有 $\sin w$ 消失；在 $w=\pi m+\pi n\tau$、$n\ne0$ 时恰一个非零整数指标对应的指数因子消失，其余因子及正规尾非零。尤其
$$
\theta_1'(0|\tau)=2q^{1/4}\prod_{n\ge1}(1-q^{2n})^3\ne0.
$$
双边指数式 $i\theta_1(w|\tau)=\sum_{n\in\mathbb Z}(-1)^n e^{i\pi\tau(n+1/2)^2}e^{i(2n+1)w}$ 给
$$
\theta_1(w+\pi|\tau)=-\theta_1(w|\tau),\qquad
\theta_1(w+\pi\tau|\tau)=-e^{-i\pi\tau-2iw}\theta_1(w|\tau).
$$
第二式通过 $n\mapsto n+1$ 重排（绝对收敛）；第一式逐项直接成立。

构造
$$
F(z)=\frac{\omega_1}{\pi\,\theta_1'(0|\tau)}
e^{\eta_1 z^2/(2\omega_1)}\theta_1(\pi z/\omega_1|\tau).
$$
其零点恰为 $\Lambda$ 且简单，$F'(0)=1$。当平移 $\omega_1$，上述 theta 准周期给 $F(z+\omega_1)=-e^{\eta_1(z+\omega_1/2)}F(z)$。当平移 $\omega_2$，指数因子及 theta 准周期共同给总指数
$$
\frac{\eta_1\omega_2}{\omega_1}z+\frac{\eta_1\omega_2^2}{2\omega_1}
-i\pi\tau-\frac{2\pi iz}{\omega_1}.
$$
由 Legendre 关系 $\eta_1\omega_2-\eta_2\omega_1=2\pi i$，它正等于 $\eta_2(z+\omega_2/2)$。故 $F$ 与 σ 具有完全相同的准周期乘子，$F/\sigma$ 整且无零（零点相消）、双周期，必常数；由两者原点导数一得常数一。于是
$$
\boxed{\sigma(z)=\frac{\omega_1}{\pi\,\theta_1'(0|\tau)}
\exp\left(\frac{\eta_1 z^2}{2\omega_1}\right)
\theta_1(\pi z/\omega_1|\tau).}
$$
这是由两种独立正规构造通过准周期与零点相互识别而得，不需要猜测一个随 $z$ 改变的比例函数。

## 97.4 从原点展开到 E₂

对上一式取对数导数（远离零点），
$$
\zeta_\Lambda(z)=\frac{\eta_1}{\omega_1}z+
\frac{\pi}{\omega_1}\frac{\theta_1'(\pi z/\omega_1|\tau)}{\theta_1(\pi z/\omega_1|\tau)} .
$$
写 $\theta_1(w)=a w+bw^3+O(w^5)$，其中 $a=\theta_1'(0)\ne0,\ b=\theta_1'''(0)/6$，则 $\theta_1'/\theta_1=1/w+(2b/a)w+O(w^3)$。第96章 ζ 展开没有一次项，故
$$
0=\frac{\eta_1}{\omega_1}+
\frac{\pi^2}{3\omega_1^2}\frac{\theta_1'''(0)}{\theta_1'(0)} .
$$
再利用乘积求三阶导数之比。去掉 $\theta_1'(0)w$ 的归一因子，剩余对数在 $w=0$ 附近的二次项由
$$
\log\frac{\sin w}{w}=-w^2/6+O(w^4),\qquad
\log\frac{1-2q^{2n}\cos2w+q^{4n}}{(1-q^{2n})^2}
=\frac{4q^{2n}}{(1-q^{2n})^2}w^2+O_n(w^4)
$$
得到。对数尾在足够小固定圆盘上一致绝对收敛，故可逐项求二阶系数。由 $\log(\theta_1(w)/(\theta_1'(0)w))=(b/a)w^2+O(w^4)$，
$$
\frac{\theta_1'''(0)}{\theta_1'(0)}=-1+24\sum_{n\ge1}\frac{q^{2n}}{(1-q^{2n})^2}.
$$
令 $Q=q^2=e^{2\pi i\tau}$，绝对收敛的双级数展开给 $\sum_{n\ge1}Q^n/(1-Q^n)^2=\sum_{k\ge1}\sigma_1(k)Q^k$，其中 $\sigma_1(k)=\sum_{d\mid k}d$。按第80章归一化 $E_2(\tau)=1-24\sum_{k\ge1}\sigma_1(k)Q^k$，因而最终得到
$$
\boxed{\eta_1=\frac{\pi^2}{3\omega_1}E_2(\tau),\qquad
\eta_2=\tau\eta_1-\frac{2\pi i}{\omega_1}.}
$$
第二式由 Legendre 关系直接给出。这里准模修正的非齐次项正是 ζ 的非周期性所必需的；若错误地把两个准周期按普通齐次权重处理，就会违反同一格胞中的留数一。对方形晶格 $\omega_1=1,\omega_2=i$，由第96章伸缩关系与 Legendre 式得 $\eta_1=\pi,\eta_2=-i\pi$，于是 $E_2(i)=3/\pi$。这为准模常数公式提供一个不用级数近似的精确核验。

## 习题

<div data-mb-exercise="ch97-ex01">

证明 σ 商的双周期性，利用主部和极点消去得到加法恒等式及 $\wp'(u)$ 的倍点表达。

</div>
<div data-mb-exercise="ch97-ex02">

用极点比较推导 ζ 加法式，并代入一个半周期得到对数导数修正。

</div>
<div data-mb-exercise="ch97-ex03">

证明 theta 的两个准周期公式，核对 σ 的 theta 表达在两个基周期下乘子完全相同。

</div>
<div data-mb-exercise="ch97-ex04">

从 ζ 原点一次项为零和 theta 正规乘积推出 $\eta_1=\pi^2 E_2(\tau)/(3\omega_1)$，再求 $\eta_2$。

</div>
<div data-mb-exercise="ch97-ex05">

结合方形晶格的伸缩对称性求 $E_2(i)$，并解释为何第二准周期中必须出现加性修正。

</div>

[本章习题解答](SOLUTIONS.md#第九十七章)
