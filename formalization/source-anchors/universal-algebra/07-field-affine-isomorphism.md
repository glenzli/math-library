# #h-591cfbb32b3a379c 生成系数的域仿射拟群同构分类

教材来源：Git 修订 `9d25a70dae453d22eb61256702227f264994e9b6` 的 `books/universal-algebra/48_finite_simple_medial_quasigroups_field_classification.md`，第 55–78 行。设域 $E,E'$ 中的非零系数分别为 $a,b$ 与 $a',b'$，取仿射常量 $d\in E,d'\in E'$。假设 $a,b$ 生成 $E$ 作为域（即包含 $a,b$ 的最小子域为 $E$）。两拟群的乘法分别为 $x*y=ax+by+d$ 和 $u*'v=a'u+b'v+d'$。有限域中此假设就是教材的 $\mathbb F_p(a,b)=E$。下述分类实际上只需要源域的生成条件，而不预设域有限。

定理 #h-95ec5bf77975d1f5（生成系数的域仿射拟群同构）：两拟群同构当且仅当存在域同构 $\sigma:E\to E'$、$r\in E'$（$r\ne0$，即单位）与 $t\in E'$，满足
$$
\sigma(a)=a',\qquad \sigma(b)=b',\qquad (1-a'-b')t=d'-r\sigma(d).
$$
所有同构恰为 $f(x)=r\sigma(x)+t$，这里同构表示双射且保持乘法及两个除法。

证明：由 @h-c9f738fa398312d3，任一拟群同构都形如 $L(x)+t$，其中 $L$ 是加法同态，并满足 $L(ax)=a'L(x)$、$L(bx)=b'L(x)$ 以及 $t-a't-b't=d'-L(d)$。因为平移可逆，$f$ 的双射性等价于 $L$ 的双射性。故 $r=L(1)\ne0$，令 $\sigma(x)=r^{-1}L(x)$，其为含幺的加法群同构，且 $\sigma(ax)=a'\sigma(x)$、$\sigma(bx)=b'\sigma(x)$。取 $x=1$ 得两系数对应等式。

为了证明乘法性，定义标量集合
$$
M=\{s\in E:\ \forall x\in E,\ \sigma(sx)=\sigma(s)\sigma(x)\}.
$$
含幺加法性和分配律给 $0,1\in M$，且 $M$ 对和、负元、积封闭。若 $s\in M$ 非零，双射性给 $\sigma(s)\ne0$，并有 $\sigma(s)\sigma(s^{-1})=1$。又因 $\sigma(s)\sigma(s^{-1}x)=\sigma(x)$，在目标域中消去 $\sigma(s)$ 即得 $\sigma(s^{-1}x)=\sigma(s^{-1})\sigma(x)$。零的逆仍为零，所以 $M$ 是子域。两个交织等式说明 $a,b\in M$；生成条件给 $M=E$，因此 $\sigma$ 对每一对元素均保持乘法，结合既有双射性和加法性成为域同构。最后 $L(d)=r\sigma(d)$，代入原常量条件并整理，得到所需等式。

反向，给上述数据，$L(x)=r\sigma(x)$ 是加法群同构，且 $L(ax)=a'L(x),\ L(bx)=b'L(x)$。常量条件恰满足前述仿射同态判据。故 $x\mapsto L(x)+t$ 保持乘法和两个除法；由 $r\ne0$ 及 $\sigma$ 双射，此映射也是双射，成为拟群同构。这同时给出“存在同构”与“存在上述域同构、标量及平移”两个条件的完整等价。
