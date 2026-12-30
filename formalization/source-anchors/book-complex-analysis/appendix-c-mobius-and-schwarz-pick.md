# #h-e7a09a9b411babbd 圆盘 Möbius 自同构与 Schwarz–Pick 不等式

定义（圆盘自同构）：圆盘到自身的全纯双射，其逆也全纯。

注 #h-eed1ba6add172f49（把内点移至圆心）：对 $a,z\in\mathbb D$，实际分式 $\phi_a(z)=(z-a)/(1-\overline a z)$ 的分母非零，$1-|\phi_a(z)|^2=(1-|a|^2)(1-|z|^2)/|1-\overline a z|^2>0$；$\phi_a(a)=0$；它是圆盘自同构，逆为 $\phi_{-a}$，且 $\phi_a'(a)=1/(1-|a|^2)$、$(\phi_{-a})'(0)=1-|a|^2$。

定理 #h-4c0b0a225fa571b5（Schwarz–Pick 不等式）：设 $f:\mathbb D\to\mathbb D$ 全纯。对任意 $a,z\in\mathbb D$，$|\phi_{f(a)}(f(z))|\le|\phi_a(z)|$，且 $|f'(a)|/(1-|f(a)|^2)\le1/(1-|a|^2)$。若第一个不等式在某对不同的点 $a,z$ 处取等，或者第二个在某点取等，则 $f$ 是圆盘自同构。反之每个圆盘自同构处处取等。

推论 #h-80ac825a5a28a215（圆盘自同构的分类）：圆盘自同构恰是 $f(z)=\lambda\phi_a(z)$，其中 $a\in\mathbb D$ 且 $|\lambda|=1$。
