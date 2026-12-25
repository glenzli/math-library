# 第五十二章　光滑射影超曲面的法丛与伴随公式

两张仿射图可以用不同的函数表示同一个零集。在零集以外，两个函数的微分甚至未必成比例；在零集上，乘法求导的额外一项却刚好消失。因此，沿着光滑零集的法向微分记得齐次方程的次数。对典范丛而言，这恰好是从环境取掉一个坐标所缺的标尺。先看最容易核对的情形：射影平面中的直线，本身就是射影直线；若把它的典范丛直接当成环境典范丛的限制，就会错差一个次数。

## 52.1　齐次式的微分如何沿零点拼起来

固定 $n\ge1$、$d\ge1$，令 $F\in\mathbb C[Z_0,\ldots,Z_n]$ 是非零的 $d$ 次齐次多项式，设 $X=\{[Z]\in\mathbb P^n:F(Z)=0\}$ 非空。和[第五十章](50_projective_space_and_homogeneous_line_bundles.md)一样，在 $U_i=\{Z_i\ne0\}$ 取归一代表 $\sigma_i=Z/Z_i$，局部方程为
$$
                  f_i=F(\sigma_i)=F(Z)/Z_i^d.
$$
在重叠处 $f_j=(Z_i/Z_j)^d f_i$。换图求导时，沿 $X$ 有
$$
            df_j|_X=(Z_i/Z_j)^d\,df_i|_X.
\tag{52.1}
$$
这里把微分看作环境余切丛限制到 $X$ 的截面，**不是**先把 $f_i$ 限制成零函数再微分。

称 $F$ 给出一个**光滑射影超曲面**，如果在每个 $p\in X$ 所在仿射图中 $df_i(p)\ne0$。由 (52.1) 该条件与图无关，也等价于：在每个非零齐次代表 $Z$ 上，所有 $F_{Z_k}(Z)$ 不同时为零。事实上在归一坐标 $Z_i=1$ 中，$df_i$ 直接读出 $k\ne i$ 的偏导；而齐次式逐项微分给出 Euler 恒等式
$$
                    \sum_{k=0}^{n} Z_k F_{Z_k}(Z)=d\,F(Z).
\tag{52.2}
$$
在零点，如果其他偏导都为零，剩下一个也必须为零。逆向显然。全纯隐函数定理使得 $X$ 是复维数 $n-1$ 的闭复子流形，且 $T_pX=\ker df_i(p)$。方程的光滑性比零点集合本身是流形更强：将一个局部横坐标 $t$ 改成 $t^2$，不会改变集合，却会使其一阶微分在零集上全为零。

记 $T Y$ 为复流形 $Y$ 的全纯切丛（即 $(1,0)$ 切丛），记 $L|_X$ 为线丛 $L$ 到 $X$ 的限制。全纯法丛定义为
$$
             N_{X/\mathbb P^n}=T\mathbb P^n|_X/TX .
$$
令 $e_i^{(d)}$ 是 $\mathcal O(d)$ 在 $U_i$ 的标架，故 $e_j^{(d)}=(Z_j/Z_i)^d e_i^{(d)}$。各图的映射 $v\mapsto df_i(v)e_i^{(d)}$ 依 (52.1) 拼成一个全局的全纯丛映射。它在每点满射，其核恰为 $TX$，所以
$$
     0\longrightarrow TX\longrightarrow T\mathbb P^n|_X
       \longrightarrow \mathcal O(d)|_X\longrightarrow0,
     \qquad
     N_{X/\mathbb P^n}\simeq\mathcal O(d)|_X.
\tag{52.3}
$$
注意这是商丛的识别，不断言存在全局全纯的互补切丛。

## 52.2　取最高外幂时，要补回哪个因子

设 $Y$ 是复流形，$X\subset Y$ 是光滑复超曲面。对偶化其切丛短正合列，得到全纯余切丛列
$$
       0\longrightarrow N_{X/Y}^{*}\longrightarrow T^*Y|_X
           \longrightarrow T^*X\longrightarrow0 .
$$
其中 $T^*$ 都取全纯对偶。局部选一枚余法标架 $\ell$，再将 $T^*X$ 的各标架 $\theta_1,\ldots,\theta_{n-1}$ 随意提升为 $\widetilde\theta_j$。将
$$
     \ell\otimes(\theta_1\wedge\cdots\wedge\theta_{n-1})
          \longmapsto
     \ell\wedge\widetilde\theta_1\wedge\cdots\wedge\widetilde\theta_{n-1}.
\tag{52.4}
$$
每项提升之差只在余法方向上，所以被第一项的楔积消掉；换余法标架或余切标架时，两边乘上同样的因子。映射在局部标架上给非零值，并与选择无关，从而是全局同构。对 $n=1$，约定零维切丛最高外幂为平凡丛、空楔积为 $1$，同样成立。由此
$$
             K_X\simeq K_Y|_X\otimes N_{X/Y}.
\tag{52.5}
$$

**定理 52.1（射影超曲面的伴随公式）。** 若非零的 $d$ 次齐次多项式 $F$ 在 $\mathbb P^n$（$n\ge1$）给出非空光滑超曲面 $X$，则 $K_X\simeq\mathcal O(d-n-1)|_X$。

**证明。** 把 (52.3) 和[第五十一章](51_canonical_bundle_and_fubini_study_form.md)的 $K_{\mathbb P^n}\simeq\mathcal O(-n-1)$ 代入 (52.5)，两个张量指数相加即得。这里正号 $+d$ 来自补回法丛。如果保留的是余法丛而忘记移项，就会得出错误的 $-d$。

## 52.3　先检查超平面，再看次数临界值

令 $H=\{Z_n=0\}\subset\mathbb P^n$。重言线在 $H$ 上就是 $\mathbb C^n$ 中的同一条线，故将 $\mathcal O(k)$ 限制到 $H\simeq\mathbb P^{n-1}$ 后，得到该较低维空间的 $\mathcal O(k)$。伴随公式给 $K_H\simeq \mathcal O(-n)$，与直接换仿射图的结论一致。

当 $d=n+1$，零集只要光滑，典范丛就平凡，因此有处处非零的全局全纯顶形式。例如 Fermat 方程 $Z_0^{n+1}+\cdots+Z_n^{n+1}=0$ 在任意非零齐次向量处至少有一个偏导非零，其零点可用两个非零坐标显式造出。丛同构已经能证明非零形式存在；下一章把具体方程变成形式，连貌似出现的分母也能逐个消掉。

## 习题

<div data-mb-exercise="ch52-ex01">

**练习 52.1。** 设 $C=\{Z_0Z_2=Z_1^2\}\subset\mathbb P^2$。证明它光滑，且 $\nu([u:v])=[u^2:uv:v^2]$ 是 $\mathbb P^1\to C$ 的双全纯同构。计算 $\nu^*(\mathcal O(1)|_C)$ 和 $\nu^*K_C$。

</div>

<div data-mb-exercise="ch52-ex02">

**练习 52.2。** 对 $n\ge2,d\ge2$，证明 Fermat 超曲面 $X=\{\sum_k Z_k^d=0\}$ 非空光滑。固定 $Z\ne0$ 代表 $p\in X$，解释用 $Z+\epsilon V$ 表示 $p$ 处切向量时，切于 $X$ 的条件是 $\sum_k Z_k^{d-1}V_k=0$，并说明把 $V$ 换成 $V+cZ$ 不影响该条件。

</div>

<div data-mb-exercise="ch52-ex03">

**练习 52.3。** 对同一个超平面 $H=\{Z_n=0\}$，比较方程 $Z_n$ 与 $Z_n^m$（整数 $m\ge2$）对 (52.3) 的影响。哪一个能计算 $H$ 作为子流形的法丛？写出另一方程在 $H$ 上的微分。

</div>

<div data-mb-exercise="ch52-ex04">

**练习 52.4。** 令 $1\le r\le n$，非零齐次式 $F_1,\ldots,F_r$ 次数分别为 $d_1,\ldots,d_r\ge1$。假设其公共零集 $X\subset\mathbb P^n$ 非空，且各局部非齐次式的微分在每个公共零点线性独立。证明 $N_{X/\mathbb P^n}\simeq\bigoplus_{a=1}^r\mathcal O(d_a)|_X$ 和 $K_X\simeq\mathcal O(\sum_a d_a-n-1)|_X$。

</div>

<div data-mb-exercise="ch52-ex05">

**练习 52.5。** 光滑次数 $d$ 的射影曲面 $S\subset\mathbb P^3$ 含有直线 $L$。证明
$0\to N_{L/S}\to N_{L/\mathbb P^3}\to N_{S/\mathbb P^3}|_L\to0$
正合，再用上一题识别 $N_{L/S}$。特别地，写出 $d=4$ 时这个丛在 $L\simeq\mathbb P^1$ 上的指数。

</div>

[本章习题解答](SOLUTIONS.md#第五十二章)
